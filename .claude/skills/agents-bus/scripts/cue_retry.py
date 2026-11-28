#!/usr/bin/env python3
"""cue_retry.py (agents-bus rev 21) — a PURE REFERENCE for the publish step's single bounded re-evaluation (SKILL §5 "Publish step",
A61 with Codex's qualification). It has no dispatch, scheduling, timer, wake or bus authority and performs no effect: it only maps two
records to a decision. A project cue wrapper calls decide() with what it has recorded and observed and remains the implementation of
the cue path (§7); a decide() result is not evidence that any wrapper called it or that any cue or wake happened.

Record schema (round 3: every critical binding is REQUIRED; a missing key, None or a wrongly typed value fails closed -> 'drop'):
  first (the recorded first attempt):
    outcome      str: 'refused-native-idle' (a refusal KNOWN to precede dispatch, for missing native-idle evidence) | 'dispatched' |
                 'refused-other' | 'uncertain' (dispatch begun, result unknown)
    refused_at   number, epoch seconds of that refusal          retried    bool, True once the one re-evaluation has been used
    instance     non-empty str, the target instance cued        generation non-empty str, the request/input generation of the attempt
    covered      non-empty list of str, the ids the attempt coalesced
  now (the current observation):
    t            number, epoch seconds                          instance   non-empty str, the target's current instance
    lifecycle    non-empty str ('active' | 'idle' are eligible)  generation non-empty str, the current request/input generation
    native_idle_fresh  bool                                      pending    list of str, ids still actionable (unread, not handled,
                                                                            cancelled or superseded)
    route        'active-wait' | 'authorized-wake' | None (None = no route: the retry is checkpointed, never a new timer)
decide(first, now) -> (action, detail): 'retry' (detail = the ids to cover), 'wait' (due time not reached; detail = seconds left),
  'defer' (due, no active wait or already authorized wake: checkpoint it for the next authorized opportunity), 'drop' (detail = reason)."""
DELAY_S = 90
LIFECYCLE_OK = ('active', 'idle')
def _str(x): return isinstance(x, str) and x != ''
def _num(x): return isinstance(x, (int, float)) and not isinstance(x, bool)
def _ids(x, nonempty): return isinstance(x, (list, tuple, set)) and all(_str(i) for i in x) and (len(x) > 0 or not nonempty)
FIRST_SCHEMA = {'outcome': _str, 'refused_at': _num, 'retried': lambda x: isinstance(x, bool), 'instance': _str, 'generation': _str,
                'covered': lambda x: _ids(x, True)}
NOW_SCHEMA = {'t': _num, 'instance': _str, 'lifecycle': _str, 'generation': _str, 'native_idle_fresh': lambda x: isinstance(x, bool),
              'pending': lambda x: _ids(x, False), 'route': lambda x: x is None or x in ('active-wait', 'authorized-wake')}
def invalid(rec, schema, label):
    if not isinstance(rec, dict): return f'invalid-record:{label}'
    for k, ok in schema.items():
        if k not in rec or not ok(rec[k]): return f'invalid-record:{label}.{k}'
    return None
def decide(first, now):
    bad = invalid(first, FIRST_SCHEMA, 'first') or invalid(now, NOW_SCHEMA, 'now')
    if bad: return 'drop', bad                                   # fail closed: a missing binding never matches
    if first['outcome'] != 'refused-native-idle':
        return 'drop', {'dispatched': 'already-dispatched', 'uncertain': 'uncertain-dispatch-not-a-refusal'}.get(first['outcome'], 'refusal-ends-attempt')
    if first['retried']: return 'drop', 'retry-already-used'
    left = first['refused_at'] + DELAY_S - now['t']
    if left > 0: return 'wait', round(left)
    if now['route'] is None: return 'defer', 'checkpoint-for-next-authorized-opportunity'
    if now['instance'] != first['instance'] or now['lifecycle'] not in LIFECYCLE_OK: return 'drop', 'instance-or-lifecycle-changed'
    if now['generation'] != first['generation']: return 'drop', 'generation-changed'
    still = sorted(set(first['covered']) & set(now['pending']))
    if not still: return 'drop', 'handled-cancelled-or-superseded'
    if not now['native_idle_fresh']: return 'drop', 'native-idle-still-missing'
    return 'retry', still
if __name__ == '__main__':
    import json, sys
    a = json.loads(sys.stdin.read()); print(json.dumps(decide(a.get('first'), a.get('now'))))
