#!/usr/bin/env python3
"""Regression probes for deadlock_check.py (rev 21): the rev-17 v2 probes B1–B5, POS, R1–R4 (fixtures and assertions unchanged), the
rev-20 heartbeat-vocabulary probes P-*, Codex's rev-20 review witnesses CX-* (F1 evidence gate incl. the round-3 unreadable root/subtree, F2 late receipt; fixtures ported verbatim
in substance from checks/codex-rev20-review-20261023T003728Z/adversarial.py), the rev-21 process-attribution probes PA-* and the rev-21 intentional-idle
probes PI-*. Builds a mock bus in a temp dir. Determinism (rev 20): every rev-17/rev-20 helper run sees a stub `ps` (no compiler process) first on PATH;
P-COMPILER-VISIBLE is the control that a visible but unattributable compiler line still suppresses D2 (rev 21: its aux-format stub line cannot be
parsed, so attribution is UNKNOWN, lean=-1/1; assertion changed from 'lean=1'). Round 1b changes two more rev-20 probes because the RFC 3339
record shape now parses: P-BLOCKED-RECORD-SYNTHETIC expects plain D2, P-UNKNOWN-NO-UNREAD uses a naive stamp; P-HEARTBEAT-* cover the parser.
Round 2 (Codex FIX 6fdb2190) adds CXR-* (its 15 process observations, ported black-box through named stub ps/lsof tables), CXI-* (its idle-contract
fixtures: live unit journal, checkpoint accepted_work, own heartbeat/inbox observations, nonterminal info) and PR-* (scripts/cue_retry.py decisions).
Round 3 adds Codex's residual cases: CXR-R1 (a spaced target path vs another seat's sibling prefix), CXI-R2 (publication validated
before closure), PR-R3 (missing critical bindings fail closed), each with controls.
Round 4 adds CXR-R4 (Codex's substring-within-one-argument case, a relative `..` climb) and a cwd-other control; raw argv text
never excludes, so the round-3 'definite other argv' control now expects outside.
Round 5 (Codex round-4 FIX): exactly two exclusions remain (editor/LSP; cwd under another seat's locked tree); CXR-PASS-outside and the
other-only-argv control now expect unknown (outside-unproved); CXR-R5 adds the spaced relative counterexample and a no-bound-tree case. The PA-* probes use the REAL process table and real
lsof (no stub, except where a probe names its stub) with processes the probe itself spawns — symlinks named lean/lake to /bin/bash blocked on a pipe —
and kills (process group, in finally). R4 checks the project watcher named by $BUS_WATCH_SH (default: the rev-17 relative path) and prints SKIP when none is found."""
import json, os, subprocess, sys, tempfile, time, pathlib, calendar
H = pathlib.Path(__file__).with_name('deadlock_check.py')
def utc(delta_s): return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(time.time() + delta_s))
def mk(root, peer_hb=None, me_hb=None, peer_handled=None, me_handled=None, msgs=()):
    for d in ('heartbeat', 'inbox/me', 'inbox/me/done', 'inbox/peer', 'inbox/peer/done', 'checkpoints/me', 'checkpoints/peer'): (root / d).mkdir(parents=True, exist_ok=True)
    if peer_hb is not None: (root / 'heartbeat/peer').write_text(peer_hb)
    if me_hb is not None: (root / 'heartbeat/me').write_text(me_hb)
    if peer_handled is not None: (root / 'checkpoints/peer/handled.json').write_text(json.dumps(peer_handled))
    if me_handled is not None: (root / 'checkpoints/me/handled.json').write_text(json.dumps(me_handled))
    for box, name, hdr, age_min in msgs:
        p = root / 'inbox' / box / f'{name}.md'; p.write_text(hdr + '\n\nbody\n'); t = time.time() - age_min * 60; os.utime(p, (t, t))
def run(root, extra=(), env=None):
    r = subprocess.run([sys.executable, '-I', str(H), '--bus', str(root), '--me', 'me', '--peer', 'peer', *extra], capture_output=True, text=True, env=ENV if env is None else env)
    return (r.stdout.strip() or r.stderr.strip())
res = []; tmp = pathlib.Path(tempfile.mkdtemp(prefix='dlprobe_'))
def stub_ps(name, out):
    d = tmp / name; d.mkdir(); s = d / 'ps'; s.write_text('#!/bin/sh\ncat <<\'PSEOF\'\n' + out + 'PSEOF\n'); s.chmod(0o755); return d
NOPS = stub_ps('ps_none', 'USER PID %CPU %MEM VSZ RSS TT STAT STARTED TIME COMMAND\n')
LEANPS = stub_ps('ps_lean', 'USER PID %CPU %MEM VSZ RSS TT STAT STARTED TIME COMMAND\nu 1 0 0 0 0 ?? S 0:00 0:00 /x/bin/lean --worker file:///f.lean\n')
ENV = dict(os.environ, PATH=f"{NOPS}:{os.environ.get('PATH', '')}")
# B1: peer handled.json is a LIST (Codex schema) -> no crash, OK
r = tmp / 'b1'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=['x', 'y'], me_handled={'handled_ids': []}); o = run(r); res.append(('B1 list-schema handled', 'VERDICT OK' in o and 'UNKNOWN' not in o, o))
# B2a: missing peer heartbeat -> UNKNOWN, no crash
r = tmp / 'b2a'; mk(r, None, f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r); res.append(('B2a missing heartbeat', 'UNKNOWN-heartbeat:peer:missing' in o, o))
# B2b: ps failure -> handled via -1 (cannot mock ps here; assert D4? branch when writes visibility missing and stale)
r = tmp / 'b2b'; mk(r, f'{utc(-7200)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r); res.append(('B2b stale + no writes-dir -> D4? unknown, not D4', 'D4?-VISIBILITY-UNKNOWN' in o and 'D4-PEER-SILENT' not in o, o))
# B3: receipt-only reply (state received) while peer waits -> D3b owed, never D3a
req = '20261020T100000Z-peer-ask-aaaaaaaa'; rcpt = '20261020T100100Z-me-rcpt-bbbbbbbb'
r = tmp / 'b3'; mk(r, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[], me_handled={'handled_ids': [req]}, msgs=[('peer', rcpt, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: received', 5)]); o = run(r); res.append(('B3 receipt is not a reply', 'D3b-REPLY-OWED-BY-ME' in o and 'D3a' not in o, o))
# B3': substantive reply unread + peer quiet -> D3a; with peer running work -> not cue-eligible
done = '20261020T100200Z-me-done-cccccccc'
r = tmp / 'b3p'; mk(r, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[], me_handled={'handled_ids': [req]}, msgs=[('peer', done, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 5)]); o = run(r); res.append(('B3+ substantive reply unread, peer quiet -> D3a', 'D3a-REPLY-AVAILABLE-UNREAD' in o, o))
w = tmp / 'b3w'; mk(w, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[], me_handled={'handled_ids': [req]}, msgs=[('peer', done, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 5)]); wd = w / 'work'; wd.mkdir(); (wd / 'f').write_text('x'); o = run(w, ('--writes-dir', str(wd))); res.append(('B3w substantive reply unread but peer has fresh writes -> not D3a cue-eligible', 'D3a-REPLY-AVAILABLE-UNREAD' not in o and 'D3a-REPLY-UNREAD(peer-busy-or-held)' in o, o))
# B4: UTC parse independent of local TZ (run under TZ=America/New_York): fresh heartbeat age ~0
r = tmp / 'b4'; mk(r, f'{utc(-30)} p idle', f'{utc(-30)} m idle', peer_handled=[], me_handled=[]); env = dict(ENV, TZ='America/New_York'); o = subprocess.run([sys.executable, '-I', str(H), '--bus', str(r), '--me', 'me', '--peer', 'peer'], capture_output=True, text=True, env=env).stdout; res.append(('B4 UTC parse under NY TZ', 'age=0m' in o or 'age=1m' in o, o.strip()))
# B5a: supersession — older message of mine with same re superseded by a newer one: only the newest is actionable; peer handled newest -> nothing actionable
old = '20261020T100300Z-me-r1-dddddddd'; new = '20261020T100400Z-me-r2-eeeeeeee'
r = tmp / 'b5a'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[new], me_handled=[], msgs=[('peer', old, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 10), ('peer', new, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 5)]); o = run(r); res.append(('B5a superseded + handled newest -> OK', 'VERDICT OK' in o, o))
# B5b: future due time on peer heartbeat -> HOLD, no D2 even with unread
r = tmp / 'b5b'; mk(r, f'{utc(-60)} p idle\nnext-due: {time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(time.time()+3600))}', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=[('peer', new, 'from: me\nto: peer\ntype: info', 10)]); o = run(r); res.append(('B5b future due -> HOLD, no D2', 'HOLD-PEER-FUTURE-DUE' in o and 'D2-' not in o, o))
# B5c: explicit hold state -> no D2
r = tmp / 'b5c'; mk(r, f'{utc(-60)} p held-for-consensus', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=[('peer', new, 'from: me\nto: peer\ntype: info', 10)]); o = run(r); res.append(('B5c explicit hold -> no D2', 'HOLD-PEER-EXPLICIT' in o and 'D2-' not in o, o))
# positive: peer idle, my actionable unread -> D2 + D1
r = tmp / 'pos'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=[('peer', new, 'from: me\nto: peer\ntype: info', 10)]); o = run(r); res.append(('POS peer idle + my actionable unread -> D2 and D1', 'D2-PEER-QUIET-UNREAD' in o and 'D1-DUAL-QUIET' in o, o))
# R1: my receipt (state received) for a request I still owe must not make D2 cue-eligible
r = tmp / 'r1'; mk(r, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[], me_handled={'handled_ids': [req]}, msgs=[('peer', rcpt, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: received', 5)]); o = run(r); res.append(('R1 receipt never D2', 'D2-' not in o and 'D3b-REPLY-OWED-BY-ME' in o, o))
# R2: substantive reply in the peer's handled record but still in its inbox -> not D3a
r = tmp / 'r2'; mk(r, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[done], me_handled={'handled_ids': [req]}, msgs=[('peer', done, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 5)]); o = run(r); res.append(('R2 handled reply not D3a', 'D3a' not in o and 'D2-' not in o, o))
# R3: newer same-re successor archived in done/ suppresses the old inbox predecessor
r = tmp / 'r3'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=[('peer', old, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 10), ('peer/done', new, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: done', 5)]); o = run(r); res.append(('R3 archived successor supersedes', 'VERDICT OK' in o, o))
# R4: watcher verdict-to-action mapping, stub (no live cue): a D2 verdict must reach cue_once
import shutil
wsrc = pathlib.Path(os.environ.get('BUS_WATCH_SH') or (pathlib.Path(__file__).resolve().parents[2] / '_tools' / 'bus_watch.sh'))
if not wsrc.exists(): print(f'SKIP R4 watcher mapping: no project watcher at {wsrc} (set BUS_WATCH_SH)')
else:
    code = 'VERDICT D2-PEER-QUIET-UNREAD | x'
    sh = f'''code="{code}"; BUS_WATCH_STUB=1; cue_once() {{ if [ -n "$BUS_WATCH_STUB" ]; then echo "WOULD-CUE ($code)"; return; fi; }}; case "$code" in *D2-PEER-QUIET-UNREAD*|*D3a-REPLY-AVAILABLE-UNREAD*) cue_once;; esac'''
    # assert the live script carries the same case pattern as the stub
    live = wsrc.read_text(); pat_ok = 'case "$code" in *D2-PEER-QUIET-UNREAD*|*D3a-REPLY-AVAILABLE-UNREAD*)' in live and 'BUS_WATCH_STUB' in live
    o = subprocess.run(['zsh', '-c', sh], capture_output=True, text=True).stdout.strip(); res.append(('R4 watcher mapping (stub)', pat_ok and 'WOULD-CUE' in o, o + (' | live pattern ok' if pat_ok else ' | LIVE PATTERN MISMATCH')))
# ---------------- rev 20: heartbeat vocabulary and cue eligibility (C1a/C1b) ----------------
def mine(n, age=10): return [('peer', f'20261022T2040{i:02d}Z-me-ask{i}-{i:08x}', f'from: me\nto: peer\ntype: request\nstate: open', age) for i in range(n)]
RECORD_TS = '2026-10-22T20:45:00.123456+00:00'   # SYNTHETIC: a reconstructed shape (RFC 3339 with microseconds and offset, after the observer note 2026-10-21T01:2xZ); the original heartbeat bytes and instant are unavailable
MALFORMED_TS = '2026-10-22T20:45:00'   # rev 21 round 1b: a naive stamp (no Z, no offset) -> unparsable
def emptydir(r): d = r / 'work'; d.mkdir(); return d
def freshdir(r): d = r / 'work'; d.mkdir(); (d / 'f').write_text('x'); return d
# P-BLOCKED: the probe of record (2026-10-22 20:45-20:58Z): heartbeat `blocked` + 4 actionable unread -> D2 (cue-eligible) + vocabulary defect
r = tmp / 'p_blocked'; mk(r, f'{utc(-60)} p blocked', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(4)); o = run(r)
res.append(('P-BLOCKED bare `blocked` + 4 actionable unread -> D2 + VOCAB-DEFECT', 'D2-PEER-QUIET-UNREAD' in o and 'VOCAB-DEFECT:peer:blocked' in o and 'actionable 4' in o and 'class peer:idle' in o, o))
# P-BLOCKED-RECORD-SYNTHETIC: a SYNTHETIC regression of the 2026-10-22 20:45-20:58Z observation (retained draft ../rev19_cue_eligibility_and_goal_check.md;
# DISCUSSION_LOG 21:00Z line 'after the "blocked" probe'); no exact historical replay is claimed. Unparsable timestamp + bare `blocked`,
# valid handled record, writes dir observed empty, ps succeeded with no compiler -> D2, not UNKNOWN
# rev 21 round 1b: RECORD_TS (RFC 3339, fractional seconds + offset) now PARSES, so the record is a valid `blocked` heartbeat: plain D2, no
# heartbeat-unknown qualifier (was: D2(heartbeat-unknown:unparsable)); the evidence gate for a truly unparsable timestamp keeps CX-F1a, P-UNKNOWN-NO-UNREAD
# and P-HEARTBEAT-MALFORMED
r = tmp / 'p_blocked_rec'; mk(r, f'{RECORD_TS} p blocked', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(4)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('P-BLOCKED-RECORD-SYNTHETIC RFC 3339 ts + `blocked` + 4 unread, no writes -> D2 (parsed), no UNKNOWN', 'D2-PEER-QUIET-UNREAD' in o and 'heartbeat-unknown' not in o and 'UNKNOWN-heartbeat' not in o and 'VOCAB-DEFECT:peer:blocked' in o, o))
# P-BLOCKED-ID: vocabulary `blocked:<id>` -> quiet, D2, no defect
r = tmp / 'p_blocked_id'; mk(r, f'{utc(-60)} p blocked:20261022T204000Z-me-ask0-00000000', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-BLOCKED-ID `blocked:<id>` + unread -> D2, no defect', 'D2-PEER-QUIET-UNREAD' in o and 'VOCAB-DEFECT' not in o and 'class peer:blocked' in o, o))
# P-BLOCKED-HOLD: `blocked:user-hold` keeps the hold -> no D2
r = tmp / 'p_blocked_hold'; mk(r, f'{utc(-60)} p blocked:user-hold', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-BLOCKED-HOLD `blocked:user-hold` -> HOLD, no D2', 'HOLD-PEER-EXPLICIT' in o and 'D2-' not in o, o))
# P-NOT-A-HOLD: `blocked:threshold` contains the letters "hold" but no hold segment -> quiet, D2
r = tmp / 'p_not_hold'; mk(r, f'{utc(-60)} p blocked:threshold', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-NOT-A-HOLD `blocked:threshold` -> D2, not HOLD', 'D2-PEER-QUIET-UNREAD' in o and 'HOLD-' not in o, o))
# P-UNKNOWN-TOKEN: `frobnicating` -> read as idle + VOCAB-DEFECT (D2 with an actionable unread item)
r = tmp / 'p_unknown_token'; mk(r, f'{utc(-60)} p frobnicating', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-UNKNOWN-TOKEN `frobnicating` -> idle + VOCAB-DEFECT', 'VOCAB-DEFECT:peer:frobnicating' in o and 'class peer:idle' in o and 'D2-PEER-QUIET-UNREAD' in o, o))
# P-UNKNOWN-NO-UNREAD: unparsable heartbeat + 0 unread -> UNKNOWN, no cue
r = tmp / 'p_unknown_nounread'; mk(r, f'{MALFORMED_TS} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r, ('--writes-dir', str(emptydir(r))))   # rev 21 round 1b: RECORD_TS now parses; a malformed stamp keeps the probe's intent
res.append(('P-UNKNOWN-NO-UNREAD unparsable + 0 unread -> UNKNOWN, no D2', 'UNKNOWN-heartbeat:peer:unparsable' in o and 'D2-' not in o, o))
# P-MISSING-WRITES0: missing heartbeat + 2 actionable unread + writes dir observed empty -> D2(heartbeat-unknown:missing)
r = tmp / 'p_missing_w0'; mk(r, None, f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(2)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('P-MISSING-WRITES0 missing hb + unread + no writes -> D2(heartbeat-unknown:missing), no UNKNOWN', 'D2-PEER-QUIET-UNREAD(heartbeat-unknown:missing)' in o and 'UNKNOWN-heartbeat' not in o, o))
# P-MISSING-NOVIS: same without a writes dir (visibility unavailable) -> UNKNOWN stays, no D2
r = tmp / 'p_missing_novis'; mk(r, None, f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(2)); o = run(r)
res.append(('P-MISSING-NOVIS missing hb + unread, writes unavailable -> UNKNOWN, no D2', 'UNKNOWN-heartbeat:peer:missing' in o and 'D2-' not in o, o))
# P-MISSING-WRITES: same with a fresh peer write -> UNKNOWN stays, no D2
r = tmp / 'p_missing_w1'; mk(r, None, f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(2)); o = run(r, ('--writes-dir', str(freshdir(r))))
res.append(('P-MISSING-WRITES missing hb + unread + fresh write -> UNKNOWN, no D2', 'UNKNOWN-heartbeat:peer:missing' in o and 'D2-' not in o, o))
# P-NO-TOKEN: parsable timestamp, no state token, unread, writes dir empty -> D2(heartbeat-unknown:no-state-token)
r = tmp / 'p_no_token'; mk(r, f'{utc(-60)} p', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('P-NO-TOKEN no state token + unread + no writes -> D2(heartbeat-unknown:no-state-token)', 'D2-PEER-QUIET-UNREAD(heartbeat-unknown:no-state-token)' in o and 'UNKNOWN-heartbeat' not in o, o))
# P-RETIRING: `retiring` is in the vocabulary and quiet -> D2, no defect
r = tmp / 'p_retiring'; mk(r, f'{utc(-60)} p retiring', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-RETIRING `retiring` + unread -> D2, no defect', 'D2-PEER-QUIET-UNREAD' in o and 'VOCAB-DEFECT' not in o, o))
# P-ACTIVE: control, `active` + unread -> no D2, no defect
r = tmp / 'p_active'; mk(r, f'{utc(-60)} p active', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-ACTIVE control `active` + unread -> no D2', 'D2-' not in o and 'VOCAB-DEFECT' not in o and 'class peer:active' in o, o))
# P-COMPILER-VISIBLE: control for the ps stub, POS fixture with a visible lean process -> no D2 (known running work)
r = tmp / 'p_compiler'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, env=dict(os.environ, PATH=f"{LEANPS}:{os.environ.get('PATH', '')}"))
res.append(('P-COMPILER-VISIBLE control: visible lean process -> no D2', 'D2-' not in o and 'lean=-1/1' in o, o))   # rev 21: was 'lean=1' (machine-wide count)
# P-GLOB: the qualified D2 code still matches the rev-17 watcher case pattern
o = subprocess.run(['/bin/sh', '-c', 'code="VERDICT D2-PEER-QUIET-UNREAD(heartbeat-unknown:missing) | x"; case "$code" in *D2-PEER-QUIET-UNREAD*|*D3a-REPLY-AVAILABLE-UNREAD*) echo WOULD-CUE;; *) echo NO-CUE;; esac'], capture_output=True, text=True).stdout.strip()
res.append(('P-GLOB qualified D2 matches the watcher pattern', o == 'WOULD-CUE', o))
# P-WAITING-HOLD-ID (O1): a waiting request id that contains the word hold stays a request id, not a hold
r = tmp / 'p_wait_hold_id'; mk(r, f'{utc(-60)} p waiting:20261022T204000Z-me-hold-review-0000abcd', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r)
res.append(('P-WAITING-HOLD-ID `waiting:<id with hold>` -> waiting, not HOLD', 'HOLD-' not in o and 'class peer:waiting' in o and 'D2-PEER-QUIET-UNREAD' in o, o))
# ---------------- Codex rev-20 review witnesses (F1, F2), same fixtures as adversarial.py ----------------
def cx(name, heartbeat, writes='none', ps_fail=False, invalid_handled=False, receipt_after=False, unreadable=None):
    root = tmp / ('cx_' + name)
    for q in ['heartbeat', 'inbox/me', 'inbox/peer/done', 'checkpoints/me', 'checkpoints/peer', 'bin']: (root / q).mkdir(parents=True, exist_ok=True)
    (root / 'heartbeat/me').write_text(utc(0) + ' m idle\n')
    if heartbeat is not None: (root / 'heartbeat/peer').write_text(heartbeat + '\n')
    (root / 'checkpoints/me/handled.json').write_text('[]')
    (root / 'checkpoints/peer/handled.json').write_text('{broken' if invalid_handled else '[]')
    msgs_ = [('20261022T200000Z-me-result-abcd', 'type: reply\nstate: done\nre: request-123')]
    if receipt_after: msgs_ += [('20261022T210000Z-me-receipt-abcd', 'type: reply\nstate: received\nre: request-123')]
    for mid, body in msgs_:
        q = root / 'inbox/peer' / (mid + '.md'); q.write_text('from: me\nto: peer\n' + body + '\n\nBody\n'); os.utime(q, (time.time() - 600, time.time() - 600))
    ps = root / 'bin/ps'; ps.write_text('#!/bin/sh\nexit ' + ('1' if ps_fail else '0') + '\n'); ps.chmod(0o755)
    extra = ()
    if writes != 'none':
        work = root / 'work'
        if writes in ('empty', 'fresh'): work.mkdir(exist_ok=True)
        if writes == 'fresh': (work / 'recent.txt').write_text('fresh target work')
        extra = ('--writes-dir', str(work))
    locked = None   # round 3: an unreadable write root or subtree (mock dirs only; permissions restored in finally)
    if unreadable == 'root': (work / 'recent.txt').write_text('target write hidden by unreadable root'); locked = work
    if unreadable == 'subtree': sub = work / 'sub'; sub.mkdir(); (sub / 'recent.txt').write_text('target write hidden by unreadable subtree'); locked = sub
    mode = locked.stat().st_mode & 0o777 if locked else None
    try:
        if locked:
            locked.chmod(0)
            try: list(locked.iterdir()); denied = False
            except PermissionError: denied = True
            if not denied: return 'FIXTURE-INVALID: listing not denied (running with privileges?)'
        return run(root, extra, env=dict(os.environ, PATH=str(root / 'bin') + ':' + os.environ.get('PATH', '')))
    finally:
        if locked: locked.chmod(mode)
o = cx('unparsable-idle-without-write-visibility', 'not-a-date p idle')
res.append(('CX-F1a unparsable idle, no write visibility -> UNKNOWN, no D2', 'D2-' not in o and 'UNKNOWN-heartbeat:peer:unparsable' in o, o))
o = cx('unparsable-idle-with-fresh-write', 'not-a-date p idle', writes='fresh')
res.append(('CX-F1a+ control: unparsable idle + fresh write -> no D2', 'D2-' not in o, o))
o = cx('missing-heartbeat-ps-failure', None, writes='empty', ps_fail=True)
res.append(('CX-F1b missing hb + empty root + ps exit 1 -> UNKNOWN, no D2', 'D2-' not in o and 'lean=-1' in o and 'UNKNOWN-heartbeat:peer:missing' in o, o))
o = cx('missing-heartbeat-nonexistent-write-root', None, writes='missing')
res.append(('CX-F1c missing hb + nonexistent write root -> writes unavailable, no D2', 'D2-' not in o and 'writes20m=-1' in o, o))
o = cx('missing-heartbeat-invalid-handled-record', None, writes='empty', invalid_handled=True)
res.append(('CX-F1d missing hb + malformed peer handled record -> UNKNOWN, no D2', 'D2-' not in o and 'UNKNOWN-handled:peer' in o and 'UNKNOWN-heartbeat:peer:missing' in o, o))
o = cx('later-receipt-must-not-hide-unread-result', utc(0) + ' p waiting:request-123', receipt_after=True)
res.append(('CX-F2 later receipt does not hide the unread done result -> D2', 'D2-PEER-QUIET-UNREAD' in o and 'actionable 1' in o, o))
res.append(('CX-F2+ same fixture: the done reply stays the substantive reply -> D3a, no D3b', 'D3a-REPLY-AVAILABLE-UNREAD' in o and 'D3b' not in o, o))
o = cx('positive-missing-heartbeat-observed-empty-known-no-compiler', None, writes='empty')
res.append(('CX-POS missing hb + valid handled + real empty root + ps ok, no compiler -> D2', 'D2-PEER-QUIET-UNREAD(heartbeat-unknown:missing)' in o, o))
# round 3 (F1 residual): Path.rglob hid listing failures; the walk must surface them (root and any descendant)
o = cx('unreadable-root', None, writes='empty', unreadable='root')
res.append(('CX-F1e missing hb + EXISTING but unreadable write root (fresh file inside) -> writes unavailable, UNKNOWN, no D2', 'D2-' not in o and 'D1-' not in o and 'writes20m=-1' in o and 'UNKNOWN-heartbeat:peer:missing' in o, o))
o = cx('unreadable-subtree', None, writes='empty', unreadable='subtree')
res.append(('CX-F1f missing hb + readable root, unreadable subdirectory with a fresh file -> writes unavailable, UNKNOWN, no D2', 'D2-' not in o and 'D1-' not in o and 'writes20m=-1' in o and 'UNKNOWN-heartbeat:peer:missing' in o, o))
o = cx('readable-empty-root', None, writes='empty')
res.append(('CX-F1-EMPTY-POS readable empty root, other gates satisfied -> zero writes -> D2', 'D2-PEER-QUIET-UNREAD(heartbeat-unknown:missing)' in o and 'writes20m=0' in o, o))
# ---------------- rev 21 round 1b: heartbeat timestamps (RFC 3339) ----------------
import datetime as _dt, re as _re
LIVE_CODEX_HB = '2026-10-23T03:54:11.639779+00:00 01a0da5c-f21b-7bc2-9a38-8b5c4d1eedfe active\nnext: UP-note bounded layout review; no locks, workers, timers or authoring\n'   # the live codex heartbeat bytes, 2026-10-23
def age_of(o):
    m = _re.search(r'peer=\S+ age=(\d+)m', o); return int(m.group(1)) if m else None
# P-HEARTBEAT-FRAC-OFFSET: the exact live codex line -> parsed (not unknown), age = now - 03:54:11.639779Z (+-1 min), class active
exp = (time.time() - _dt.datetime(2026, 10, 23, 3, 54, 11, 639779, tzinfo=_dt.timezone.utc).timestamp()) / 60
r = tmp / 'p_hb_frac'; mk(r, LIVE_CODEX_HB, f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r, ('--writes-dir', str(emptydir(r))))
a = age_of(o)
res.append(('P-HEARTBEAT-FRAC-OFFSET the live codex line (fractional seconds + "+00:00") -> parsed, age correct, not UNKNOWN', 'UNKNOWN-heartbeat' not in o and 'class peer:active' in o and a is not None and abs(a - exp) <= 1.0, o))
# P-HEARTBEAT-OFFSET-NONZERO: a fresh stamp written with a -04:00 offset and an idle token + unread -> age ~1m (offset applied), D2 (not heartbeat-unknown)
t_ = _dt.datetime.now(_dt.timezone(_dt.timedelta(hours=-4))) - _dt.timedelta(seconds=60)
r = tmp / 'p_hb_offset'; mk(r, t_.isoformat() + ' p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('P-HEARTBEAT-OFFSET-NONZERO fresh "-04:00" stamp + idle + unread -> age 1m, D2 (parsed)', age_of(o) in (0, 1, 2) and 'D2-PEER-QUIET-UNREAD' in o and 'heartbeat-unknown' not in o, o))
# P-HEARTBEAT-Z: the rev-17 form `%Y-%m-%dT%H:%M:%SZ` still parses
r = tmp / 'p_hb_z'; mk(r, f'{utc(-120)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('P-HEARTBEAT-Z `...SSZ` stamp -> parsed, age 2m, D2', age_of(o) in (1, 2, 3) and 'UNKNOWN-heartbeat' not in o and 'D2-PEER-QUIET-UNREAD' in o and 'heartbeat-unknown' not in o, o))
# P-HEARTBEAT-MALFORMED: garbage, a naive stamp (no offset), a wrong date/time separator, out-of-range fields and an offset of 24 h -> unparsable, as before
mal = []
for i, bad in enumerate(('garbage', '2026-10-23T03:54:11.639779', '2026-10-23_03:54:11Z', '2026-13-40T25:61:61Z', '2026-10-23T03:54:11+24:00')):
    r = tmp / f'p_hb_bad{i}'; mk(r, f'{bad} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r); mal.append(o)
res.append(('P-HEARTBEAT-MALFORMED garbage | naive | wrong separator | out-of-range | offset +24:00 -> UNKNOWN-heartbeat:peer:unparsable', all('UNKNOWN-heartbeat:peer:unparsable' in x and 'age=n/a' in x for x in mal), ' || '.join(x[:90] for x in mal)))
# ---------------- rev 21: process attribution (O4), REAL process table, processes spawned and killed here ----------------
import signal
FAKE = tmp / 'fakebin'; FAKE.mkdir()
for n in ('lean', 'lake'): os.symlink('/bin/bash', FAKE / n)   # comm = <tmp>/fakebin/<n>: basename lean/lake; bash stays resident on a builtin `read`
REALENV = dict(os.environ)
OWNED = []
def spawn(name, words, cwd, script='read -r x', env=None):
    """one owned process (own session/process group): `<name> -c <script> <name> <words...>`, blocked on a pipe until killed"""
    p = subprocess.Popen([str(FAKE / name), '-c', script, name, *words], cwd=str(cwd), stdin=subprocess.PIPE, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True, env=dict(REALENV, **(env or {})))
    OWNED.append(p); return p
def visible(pids, n_children=0, timeout=5.0):
    t0 = time.time()
    while time.time() - t0 < timeout:
        out = subprocess.run(['ps', '-axww', '-o', 'pid=,ppid=,comm='], capture_output=True, text=True).stdout
        rows = [l.split(None, 2) for l in out.splitlines()]
        have = {int(r[0]) for r in rows if len(r) > 2}
        kids = [r for r in rows if len(r) > 2 and int(r[1]) in pids and str(FAKE) in r[2]]
        if set(pids) <= have and len(kids) >= n_children: return True
        time.sleep(0.1)
    return False
def kill_owned():
    for p in OWNED:
        try: os.killpg(p.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError): pass
        try: p.stdin.close()
        except Exception: pass
        try: p.wait(timeout=5)
        except Exception: pass
    OWNED.clear()
def lock(root, key, alias, resource, kind='dir'):
    d = root / 'locks' / key; d.mkdir(parents=True)
    (d / 'OWNER').write_text(json.dumps({'alias': alias, 'instance_id': 'probe', 'resource': str(resource), 'purpose': 'probe', 'utc': utc(0)}))
    bp = root / 'bindings.json'; b = json.loads(bp.read_text()) if bp.exists() else {'keys': {}}
    b['keys'][key] = {'kind': kind, 'resource': str(resource)}; bp.write_text(json.dumps(b))
def pa_fixture(name):
    r = tmp / name; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1))
    work = r / 'work'; work.mkdir(); return r, work
def stub_lsof(name):
    d = tmp / name; d.mkdir(); s_ = d / 'lsof'; s_.write_text('#!/bin/sh\nexit 1\n'); s_.chmod(0o755); return d
try:
    outside = tmp / 'elsewhere'; outside.mkdir()
    # PA-EDITOR-ONLY (today's case, 2026-10-23 ~03:17Z: lean=4 from the user's editor workers withheld every cue): an editor-style
    # `lean --server --worker` OUTSIDE the target tree, beside whatever the user's real editor runs -> attributed 0, D2 eligible
    r, work = pa_fixture('pa_editor_only'); pkg = r / 'pkg'; (pkg / '.lake').mkdir(parents=True); lock(r, 'build-pkg', 'peer', pkg / '.lake', 'build')
    e = spawn('lean', ['--server', '--worker', f'file://{outside}/Editor.lean'], outside)
    vis = visible([e.pid]); o = run(r, ('--writes-dir', str(work)), env=REALENV)
    res.append(('PA-EDITOR-ONLY editor-style `lean --server --worker` outside the target tree (real ps) -> attributed 0, D2', vis and 'D2-PEER-QUIET-UNREAD' in o and 'lean=0/' in o and 'UNKNOWN-attr' not in o and 'editor=0,' not in o, o))
    kill_owned()
    # PA-EDITOR-IN-TREE (Codex O4 caveat: cwd alone includes editor workers): `lake serve` with cwd IN the target's bound tree and its child
    # `lean` (no LSP flag of its own; the file it compiles is in the tree) -> both excluded by the LSP chain -> attributed 0, D2
    r, work = pa_fixture('pa_editor_in_tree'); pkg = r / 'pkg'; (pkg / '.lake').mkdir(parents=True); lock(r, 'build-pkg', 'peer', pkg / '.lake', 'build')
    e = spawn('lake', ['serve', '--', str(pkg)], pkg, script='"$LEANB" -c "read -r x" lean "$3/Main.lean" <&0 & read -r x', env={'LEANB': str(FAKE / 'lean')})
    vis = visible([e.pid], n_children=1); o = run(r, ('--writes-dir', str(work)), env=REALENV)
    res.append(('PA-EDITOR-IN-TREE `lake serve` + child `lean` inside the bound tree (real ps) -> excluded as editor, attributed 0, D2', vis and 'D2-PEER-QUIET-UNREAD' in o and 'lean=0/' in o and 'UNKNOWN-attr' not in o, o))
    kill_owned()
    # PA-TARGET-BUILD: a `lake build`-like process with cwd under the package root of the peer's locked build key -> attributed 1 -> no cue
    r, work = pa_fixture('pa_target_build'); pkg = r / 'pkg'; (pkg / '.lake').mkdir(parents=True); lock(r, 'build-pkg', 'peer', pkg / '.lake', 'build')
    b = spawn('lake', ['build'], pkg)
    vis = visible([b.pid]); o = run(r, ('--writes-dir', str(work)), env=REALENV)
    res.append(('PA-TARGET-BUILD `lake build` in the peer-locked package root (real ps) -> attributed 1, no D2', vis and 'D2-' not in o and 'lean=1/' in o and 'target=1' in o, o))
    kill_owned()
    # PA-TARGET-WRITES-DIR: the same build under the --writes-dir (no lock) -> attributed 1 -> no cue
    r, work = pa_fixture('pa_target_wd'); sub = work / 'sub'; sub.mkdir()
    b = spawn('lake', ['build'], sub)
    vis = visible([b.pid]); o = run(r, ('--writes-dir', str(work)), env=REALENV)
    res.append(('PA-TARGET-WRITES-DIR `lake build` under the --writes-dir (real ps) -> attributed 1, no D2', vis and 'D2-' not in o and 'lean=1/' in o, o))
    kill_owned()
    # PA-OTHER-SEAT: a lean process in a tree locked by a DIFFERENT seat, nested inside the peer's --writes-dir -> that seat's, attributed 0, D2
    r, work = pa_fixture('pa_other_seat'); ot = work / 'other_tree'; ot.mkdir(); lock(r, 'other-key', 'other', ot)
    b = spawn('lean', [f'{ot}/Other.lean'], ot)
    vis = visible([b.pid]); o = run(r, ('--writes-dir', str(work)), env=REALENV)
    res.append(('PA-OTHER-SEAT `lean` in another seat\'s locked tree inside the peer\'s writes dir (real ps) -> attributed 0, D2', vis and 'D2-PEER-QUIET-UNREAD' in o and 'lean=0/' in o and 'other-seat=1' in o, o))
    kill_owned()
    # PA-ATTR-UNKNOWN-LSOF: a non-editor `lake build` in the peer's bound tree, lsof failing (stub lsof exit 1, real ps) -> -1, UNKNOWN, no cue
    r, work = pa_fixture('pa_unknown_lsof'); pkg = r / 'pkg'; (pkg / '.lake').mkdir(parents=True); lock(r, 'build-pkg', 'peer', pkg / '.lake', 'build')
    b = spawn('lake', ['build'], pkg); L = stub_lsof('lsof_fail')
    vis = visible([b.pid]); o = run(r, ('--writes-dir', str(work)), env=dict(REALENV, PATH=f"{L}:{REALENV.get('PATH', '')}"))
    res.append(('PA-ATTR-UNKNOWN-LSOF lsof fails for an in-tree candidate (real ps, stub lsof) -> lean=-1, UNKNOWN-attr, no D2', vis and 'D2-' not in o and 'lean=-1/' in o and 'UNKNOWN-attr:' in o, o))
    # PA-ATTR-UNKNOWN-NOLSOF: same process, lsof not on PATH (PATH = a dir holding only a `ps` link to the real ps) -> -1, UNKNOWN, no cue
    NL = tmp / 'nolsof'; NL.mkdir(); os.symlink(shutil.which('ps') or '/bin/ps', NL / 'ps')
    o = run(r, ('--writes-dir', str(work)), env=dict(REALENV, PATH=str(NL)))
    res.append(('PA-ATTR-UNKNOWN-NOLSOF lsof unavailable (real ps) -> lean=-1, UNKNOWN-attr:lsof-unavailable, no D2', vis and 'D2-' not in o and 'lean=-1/' in o and 'UNKNOWN-attr:lsof-unavailable' in o, o))
    kill_owned()
finally:
    kill_owned()
# PA-ATTR-UNKNOWN-PARENT (stub table, named): a `lean` compiling a file in the bound tree whose parent pid is absent from the table -> chain
# undecidable -> -1, UNKNOWN-attr:chain-unknown, no cue (a missing parent cannot be produced on the real table without racing)
r, work = pa_fixture('pa_unknown_parent'); pkg = r / 'pkg'; pkg.mkdir(); lock(r, 'src-pkg', 'peer', pkg)
PT = tmp / 'ps_parent'; PT.mkdir(); st = PT / 'ps'
st.write_text('#!/bin/sh\ncase "$*" in\n  *comm*) echo "999999 999998 /x/bin/lean";;\n  *args*) echo "999999 /x/bin/lean ' + str(pkg) + '/Orphan.lean";;\n  *-p*) echo "999999";;\nesac\nexit 0\n'); st.chmod(0o755)
o = run(r, ('--writes-dir', str(work)), env=dict(REALENV, PATH=f"{PT}:{REALENV.get('PATH', '')}"))
res.append(('PA-ATTR-UNKNOWN-PARENT in-tree `lean`, parent missing from the table (stub ps) -> lean=-1, UNKNOWN-attr:chain-unknown, no D2', 'D2-' not in o and 'lean=-1/1' in o and 'chain-unknown' in o, o))
# ---------------- rev 21: intentional idle vs stall (user ruling 2026-10-23) ----------------
# PI-INTENTIONAL: both idle, inboxes drained, no owed reply, no locks, write root observed empty, REAL ps (editor workers excluded) -> OK-INTENTIONAL-IDLE
r = tmp / 'pi_intentional'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); o = run(r, ('--writes-dir', str(emptydir(r))), env=REALENV)
res.append(('PI-INTENTIONAL both idle, nothing pending, all inputs observed (real ps) -> OK-INTENTIONAL-IDLE, no PENDING line', 'VERDICT OK-INTENTIONAL-IDLE(' in o and 'PENDING:' not in o and 'STALL' not in o, o))
# PI-STALL-PENDING-PEER: both idle, one actionable message of mine unread at the peer -> STALL + exactly one PENDING line naming the peer
r = tmp / 'pi_stall_peer'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, ('--writes-dir', str(emptydir(r))))
pl = [l for l in o.splitlines() if l.startswith('PENDING:')]
res.append(('PI-STALL-PENDING-PEER one unread item owed by the peer -> STALL-DUAL-QUIET(pending=1) + PENDING:peer:unread:<id>', 'STALL-DUAL-QUIET(pending=1)' in o and pl == ['PENDING:peer:unread:20261022T204000Z-me-ask0-00000000'], o))
# PI-STALL-PENDING-ME: both idle, one actionable message of the peer unhandled by me -> STALL + one PENDING line naming me (+ D5)
r = tmp / 'pi_stall_me'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=[('me', '20261022T204100Z-peer-ask-0000beef', 'from: peer\nto: me\ntype: request', 10)]); o = run(r, ('--writes-dir', str(emptydir(r))))
pl = [l for l in o.splitlines() if l.startswith('PENDING:')]
res.append(('PI-STALL-PENDING-ME one unhandled item owed by me -> STALL-DUAL-QUIET(pending=1) + PENDING:me:unhandled:<id> + D5', 'STALL-DUAL-QUIET(pending=1)' in o and 'D5-I-OWE' in o and pl == ['PENDING:me:unhandled:20261022T204100Z-peer-ask-0000beef'], o))
# PI-STALL-LOCK: both idle, nothing unread, the peer still holds a bus lock -> STALL + PENDING:peer:lock:<key>
r = tmp / 'pi_stall_lock'; mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[]); wd = emptydir(r); lt = r / 'locked'; lt.mkdir(); lock(r, 'src-x', 'peer', lt); o = run(r, ('--writes-dir', str(wd)))
res.append(('PI-STALL-LOCK peer idle holding a lock -> STALL + PENDING:peer:lock:src-x', 'STALL-DUAL-QUIET(pending=1)' in o and 'PENDING:peer:lock:src-x' in o, o))
# PI-STALL-ACCEPTED: the peer waits on a request I only ACCEPTED (reply read) -> STALL + PENDING:me:accepted-unfinished:<req>
acc = '20261020T100500Z-me-acc-ffffffff'
r = tmp / 'pi_stall_acc'; mk(r, f'{utc(-60)} p waiting:{req}', f'{utc(-60)} m idle', peer_handled=[acc], me_handled={'handled_ids': [req]}, msgs=[('peer', acc, f'from: me\nto: peer\ntype: reply\nre: {req}\nstate: accepted', 5)]); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('PI-STALL-ACCEPTED accepted-but-unfinished unit -> STALL + PENDING:me:accepted-unfinished:<req>', 'STALL-DUAL-QUIET(pending=1)' in o and f'PENDING:me:accepted-unfinished:{req}' in o, o))
# PI-ACTIVE-NOT-STALL: control, peer active with an unread item -> neither intentional nor stall (someone is working)
r = tmp / 'pi_active'; mk(r, f'{utc(-60)} p active', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); o = run(r, ('--writes-dir', str(emptydir(r))))
res.append(('PI-ACTIVE-NOT-STALL control: peer active -> no STALL, no OK-INTENTIONAL-IDLE, no PENDING line', 'STALL' not in o and 'INTENTIONAL' not in o and 'PENDING:' not in o, o))
# ---------------- rev 21 round 2: Codex FIX 6fdb2190 witnesses, ported black-box (stub ps/lsof tables named per probe) ----------------
# F1 conservative attribution: the 15 observations of checks/codex-rev21-review-20261023T040622Z/process_review_attempt1/probe_attribution.py,
# fed to the helper through a stub `ps` (comm table | args table | `-p` re-list) and a stub or absent `lsof`; peer idle + 1 actionable unread
# + empty writes dir, so "no D2" = the cue stays suppressed and "D2" = positively excluded work.
def table_case(name, comm, args, lsof=None, relist=(1, ''), args_rc=0, trees=('/fixture/target',), locks_=(), bad_lock=False, writes=True):
    r = tmp / ('tc_' + name); mk(r, f'{utc(-60)} p idle', f'{utc(-60)} m idle', peer_handled=[], me_handled=[], msgs=mine(1)); wd = emptydir(r)
    for k, a, res_ in locks_: lock(r, k, a, res_)
    if bad_lock: (r / 'locks/broken').mkdir(parents=True); (r / 'locks/broken/OWNER').write_text('{broken')
    d = r / 'bin'; d.mkdir()
    for fn, txt in (('comm', comm), ('args', args), ('relist', relist[1])): (d / fn).write_text(txt)
    (d / 'ps').write_text('#!/bin/sh\ncase "$*" in\n  *comm=*) /bin/cat "%s/comm"; exit 0;;\n  *args=*) /bin/cat "%s/args"; exit %d;;\n  *-p*) /bin/cat "%s/relist"; exit %d;;\nesac\nexit 2\n' % (d, d, args_rc, d, relist[0]))
    (d / 'ps').chmod(0o755)
    if lsof is not None:
        (d / 'lsof.out').write_text(lsof[1]); (d / 'lsof').write_text('#!/bin/sh\n/bin/cat "%s/lsof.out"\nexit %d\n' % (d, lsof[0])); (d / 'lsof').chmod(0o755)
    extra = ['--writes-dir', str(wd)] if writes else []
    for t in trees: extra += ['--work-tree', t]
    return run(r, tuple(extra), env=dict(REALENV, PATH=str(d)))   # PATH = the stub dir only: no real ps/lsof can answer
SH = '10 1 /bin/zsh\n'; SA = '10 zsh\n'
def L(*rows): return (0, ''.join(f'p{p}\nfcwd\nn{c}\n' for p, c in rows))
def cue(o): return 'D2-PEER-QUIET-UNREAD' in o
o = table_case('target_build', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target')))
res.append(('CXR-PASS-target-build -> target=1, no D2', not cue(o) and 'lean=1/' in o, o))
o = table_case('outside', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/outside/Main.lean\n', L((20, '/fixture/outside')))
res.append(('CXR-PASS-outside complete argv and cwd outside -> round 5: outside unproved, unknown, no D2', not cue(o) and 'lean=-1/' in o and 'outside-unproved' in o, o))   # round 5: was outside=1, D2
o = table_case('own_lsp', SH + '20 10 /opt/bin/lean\n', SA + '20 lean --server /fixture/target\n', L((20, '/fixture/target')))
res.append(('CXR-PASS-own-lsp `lean --server` -> editor=1, D2', cue(o) and 'editor=1' in o, o))
o = table_case('ancestor_lsp', SH + '30 10 /opt/bin/lake\n20 30 /opt/bin/lean\n', SA + '30 lake serve\n20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target'), (30, '/fixture/target')))
res.append(('CXR-PASS-ancestor-lsp child of `lake serve` -> editor=2, D2', cue(o) and 'editor=2' in o, o))
o = table_case('editor_host', '10 1 /Applications/Code Helper (Plugin)\n20 10 /opt/bin/lean\n', '10 Code Helper (Plugin)\n20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target')))
res.append(('CXR-PASS-editor-host nearest ancestor Code Helper -> editor=1, D2', cue(o) and 'editor=1' in o, o))
o = table_case('other_wins', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/other')), locks_=[('other-key', 'other', '/fixture/other')])
res.append(('CXR-PASS-other-locked-tree-wins cwd in another seat\'s tree -> other-seat=1, D2', cue(o) and 'other-seat=1' in o, o))
o = table_case('missing_parent', SH + '20 999 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target')))
res.append(('CXR-PASS-missing-parent-in-target -> unknown (chain-unknown), no D2', not cue(o) and 'lean=-1/' in o and 'chain-unknown' in o, o))
o = table_case('unreadable_locks', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target')), bad_lock=True)
res.append(('CXR-PASS-unreadable-locks-with-candidate -> unknown, no D2', not cue(o) and 'lean=-1/' in o and 'locks-unreadable' in o, o))
o = table_case('missing_args', SH + '20 10 /opt/bin/lean\n', SA, L((20, '/fixture/outside')))
res.append(('CXR-FIX-missing-args-known-outside-cwd (F1.1) -> unknown (args-missing), no D2', not cue(o) and 'lean=-1/' in o and 'args-missing' in o, o))
o = table_case('spaces', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target with spaces/Main.lean\n', L((20, '/fixture/outside')), trees=('/fixture/target with spaces',))
res.append(('CXR-FIX-absolute-argv-path-with-spaces (F1.2) -> target=1, no D2', not cue(o) and 'lean=1/' in o, o))
o = table_case('relist_bad', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/outside/Main.lean\n', (1, ''), relist=(0, 'unparsable pid row\n'))
res.append(('CXR-FIX-malformed-relist (F1.3) -> not vanished: unknown (relist-unparsable), no D2', not cue(o) and 'vanished=0' in o and 'lean=-1/' in o and 'relist-unparsable' in o, o))
o = table_case('relist_clean', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/outside/Main.lean\n', (1, ''), relist=(1, ''))
res.append(('CXR-control well-formed empty re-list -> vanished=1 (positive cessation), D2', cue(o) and 'vanished=1' in o, o))
o = table_case('second_ps_fail', SH + '20 10 /opt/bin/lean\n', '', L((20, '/fixture/outside')), args_rc=1)
res.append(('CXR-FIX-second-ps-failure-forgets-seen-compiler (F1.4) -> unknown (args-table-failed), no D2', not cue(o) and 'lean=-1/' in o and 'args-table-failed' in o, o))
o = table_case('cwd_other_ambiguous', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', None, locks_=[('other-key', 'other', '/fixture/other')])
res.append(('CXR-FIX-missing-cwd-argv-target-other-seat-unresolved (F1.5) -> unknown (other-seat-ambiguous), no D2', not cue(o) and 'lean=-1/' in o and 'other-seat-ambiguous' in o, o))
o = table_case('cwd_unknown_no_other', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', None)
res.append(('CXR-control missing cwd, argv in the target tree, no other seat -> target=1, no D2', not cue(o) and 'lean=1/' in o, o))
o = table_case('args_only_pid', SH, SA + '20 lean /fixture/target/Main.lean\n', L())
res.append(('CXR-FIX-args-only-pid-ignored (F1.6) -> reported unknown (args-only-candidate), no D2', not cue(o) and 'lean=-1/1' in o and 'args-only-candidate' in o, o))
# F2/F3/F4 idle contract: the fixtures of checks/codex-rev21-review-20261023T040622Z/idle_adversarial.py (empty ps stub, mock roots)
def idle_fx(name):
    r = tmp / ('ix_' + name)
    for q in ['heartbeat', 'inbox/me/done', 'inbox/peer/done', 'checkpoints/me/units', 'checkpoints/peer/units', 'locks', 'bin', 'work']: (r / q).mkdir(parents=True, exist_ok=True)
    for a in ('me', 'peer'):
        (r / f'heartbeat/{a}').write_text(utc(0) + f' {a}-instance idle\n'); (r / f'checkpoints/{a}/handled.json').write_text('[]')
    (r / 'bindings.json').write_text('{"keys":{}}'); ps_ = r / 'bin/ps'; ps_.write_text('#!/bin/sh\nexit 0\n'); ps_.chmod(0o755); return r
def idle_run(r): return run(r, ('--writes-dir', str(r / 'work')), env=dict(os.environ, PATH=str(r / 'bin') + ':' + os.environ.get('PATH', '')))
o = idle_run(idle_fx('baseline'))
res.append(('CXI-control all observed empty -> OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o, o))
r = idle_fx('s999'); (r / 'checkpoints/me/units/S999.json').write_text(json.dumps({'unit_id': 'S999', 'attempt': 1, 'request_id': 'request-live-999', 'task': 'unit-999', 'parent_instance': 'me-instance', 'execution_state': 'planned', 'actionability': 'actionable', 'publication_state': 'not_started', 'cancelled': False, 'superseded': False, 'next_safe_action': 'start the accepted bounded unit'})); o = idle_run(r)
res.append(('CXI-FIX-F2 accepted planned unit S999 in the live journal -> STALL + PENDING:me:accepted-unfinished:S999', 'STALL-DUAL-QUIET' in o and 'PENDING:me:accepted-unfinished:S999' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('cp_accepted'); (r / 'checkpoints/peer/checkpoint.json').write_text(json.dumps({'instance': 'peer-instance', 'accepted_work': ['accepted bounded task not completed'], 'pending_request': None, 'owned_locks': []})); o = idle_run(r)
res.append(('CXI-FIX-F2 peer checkpoint accepted_work -> STALL + PENDING:peer:accepted-unfinished:checkpoint.accepted_work', 'STALL-DUAL-QUIET' in o and 'PENDING:peer:accepted-unfinished:checkpoint.accepted_work' in o, o))
r = idle_fx('closed_unit'); (r / 'checkpoints/me/units/U1.json').write_text(json.dumps({'unit_id': 'U1', 'attempt': 2, 'execution': 'closed', 'publication': 'not_started', 'actionability': 'completed'})); (r / 'checkpoints/me/units/U1-a1.json').write_text(json.dumps({'unit_id': 'U1', 'attempt': 1, 'execution': 'failed', 'publication': 'not_started'})); o = idle_run(r)
res.append(('CXI-control latest attempt closed (live journal field names; an earlier failed attempt) -> OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o, o))
r = idle_fx('unit_unknown'); (r / 'checkpoints/peer/units/U9.json').write_text(json.dumps({'unit_id': 'U9', 'attempt': 1, 'execution': 'frobnicated'})); o = idle_run(r)
res.append(('CXI-F2 unsupported execution state -> OK-IDLE-UNVERIFIED(units:peer:U9)', 'OK-IDLE-UNVERIFIED(' in o and 'units:peer:U9' in o, o))
r = idle_fx('units_unreadable'); ud = r / 'checkpoints/me/units'; (ud / 'S1.json').write_text(json.dumps({'unit_id': 'S1', 'execution': 'planned'})); um = ud.stat().st_mode & 0o777
try:
    ud.chmod(0)
    try: list(ud.iterdir()); den = False
    except PermissionError: den = True
    o = idle_run(r) if den else 'FIXTURE-INVALID: listing not denied'
finally: ud.chmod(um)
res.append(('CXI-F2 unreadable units dir -> OK-IDLE-UNVERIFIED(units:me), never intentional', 'OK-IDLE-UNVERIFIED(' in o and 'units:me' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('own_hb'); (r / 'heartbeat/me').write_text('not-a-date me-instance idle\n'); o = idle_run(r)
res.append(('CXI-FIX-F3 own heartbeat unparsable -> OK-IDLE-UNVERIFIED(heartbeat:me)', 'OK-IDLE-UNVERIFIED(' in o and 'heartbeat:me' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('own_inbox_missing'); (r / 'inbox/me/done').rmdir(); (r / 'inbox/me').rmdir(); o = idle_run(r)
res.append(('CXI-FIX-F3 own inbox missing -> OK-IDLE-UNVERIFIED(inbox:me:missing) + UNKNOWN-inbox', 'OK-IDLE-UNVERIFIED(' in o and 'inbox:me:missing' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('own_inbox_unreadable'); box = r / 'inbox/me'; bm_ = box.stat().st_mode & 0o777
try:
    box.chmod(0)
    try: list(box.iterdir()); den = False
    except PermissionError: den = True
    o = idle_run(r) if den else 'FIXTURE-INVALID: listing not denied'
finally: box.chmod(bm_)
res.append(('CXI-FIX-F3 own inbox listing denied -> OK-IDLE-UNVERIFIED(inbox:me:unreadable)', 'OK-IDLE-UNVERIFIED(' in o and 'inbox:me:unreadable' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('info_only'); rq = 'request-waited-123'; (r / 'heartbeat/peer').write_text(utc(0) + ' peer-instance waiting:' + rq + '\n'); mid = '20261023T010000Z-me-progress-123'
q = r / 'inbox/peer/done' / (mid + '.md'); q.write_text('from: me\nto: peer\ntype: info\nid: ' + mid + '\nsender-session: me-instance\ntask: demo\nre: ' + rq + '\n\nStill working\n'); os.utime(q, (time.time() - 600, time.time() - 600)); o = idle_run(r)
res.append(('CXI-FIX-F4 awaited request answered only by an archived info ("Still working") -> STALL + PENDING:me:reply-owed + D3b', 'STALL-DUAL-QUIET' in o and f'PENDING:me:reply-owed:{rq}' in o and 'D3b-' in o and 'INTENTIONAL' not in o, o))
r = idle_fx('done_handled'); (r / 'heartbeat/peer').write_text(utc(0) + ' peer-instance waiting:' + rq + '\n'); mid = '20261023T010100Z-me-result-124'
q = r / 'inbox/peer/done' / (mid + '.md'); q.write_text('from: me\nto: peer\ntype: reply\nid: ' + mid + '\nre: ' + rq + '\nstate: done\n\nDone\n'); (r / 'checkpoints/peer/handled.json').write_text(json.dumps([mid])); o = idle_run(r)
res.append(('CXI-control archived valid `done` reply, handled -> not owed: OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o and 'PENDING:' not in o, o))
r = idle_fx('cp_pending_request'); (r / 'checkpoints/me/checkpoint.json').write_text(json.dumps({'accepted_work': [], 'pending_request': 'request-from-me-77'})); o = idle_run(r)
res.append(('CXI-F2 my checkpoint pending_request with no reply -> STALL + PENDING:peer:reply-owed:request-from-me-77', 'PENDING:peer:reply-owed:request-from-me-77' in o, o))
# A61 qualification: the reference decision scripts/cue_retry.py (pure; no dispatch, timer or bus access)
import importlib.util as _ilu
_sp = _ilu.spec_from_file_location('cue_retry', H.with_name('cue_retry.py')); CR = _ilu.module_from_spec(_sp); _sp.loader.exec_module(CR)
F0 = {'outcome': 'refused-native-idle', 'refused_at': 1000.0, 'retried': False, 'instance': 'i1', 'generation': 'g1', 'covered': ['m1', 'm2']}
N0 = {'t': 1095.0, 'instance': 'i1', 'lifecycle': 'idle', 'native_idle_fresh': True, 'generation': 'g1', 'pending': ['m1', 'm2'], 'route': 'active-wait'}
def dec(f=None, n=None): return CR.decide(dict(F0, **(f or {})), dict(N0, **(n or {})))
for nm, got, want in [
    ('PR-ELIGIBLE known pre-dispatch native-idle refusal, 95 s, same instance/lifecycle/generation, fresh native idle -> retry both ids', dec(), ('retry', ['m1', 'm2'])),
    ('PR-PARTIAL one covered id handled since -> retry the remaining id only', dec(n={'pending': ['m2', 'm9']}), ('retry', ['m2'])),
    ('PR-DUE-NOT-REACHED 60 s after the refusal -> wait 30 s', dec(n={'t': 1060.0}), ('wait', 30)),
    ('PR-NO-ROUTE due but no active wait or authorized wake -> defer to the checkpoint (no new timer)', dec(n={'route': None}), ('defer', 'checkpoint-for-next-authorized-opportunity')),
    ('PR-SUPERSEDED every covered id handled/cancelled/superseded -> drop', dec(n={'pending': []}), ('drop', 'handled-cancelled-or-superseded')),
    ('PR-GENERATION input generation changed -> drop (the new publish owns its attempt)', dec(n={'generation': 'g2'}), ('drop', 'generation-changed')),
    ('PR-LIFECYCLE target retired / instance replaced -> drop', dec(n={'lifecycle': 'retired'}), ('drop', 'instance-or-lifecycle-changed')),
    ('PR-STILL-NO-NATIVE-IDLE fresh native-idle evidence still missing -> drop (the one re-evaluation is spent)', dec(n={'native_idle_fresh': False}), ('drop', 'native-idle-still-missing')),
    ('PR-UNKNOWN-OUTCOME the first dispatch is uncertain -> drop, never retried on silence', dec(f={'outcome': 'uncertain'}), ('drop', 'uncertain-dispatch-not-a-refusal')),
    ('PR-DISPATCHED a cue was already dispatched -> drop', dec(f={'outcome': 'dispatched'}), ('drop', 'already-dispatched')),
    ('PR-ONCE the re-evaluation was already used -> drop', dec(f={'retried': True}), ('drop', 'retry-already-used')),
    ('PR-OTHER-REFUSAL a refusal for another reason ends the attempt -> drop', dec(f={'outcome': 'refused-other'}), ('drop', 'refusal-ends-attempt'))]:
    res.append((nm, tuple(got) == want, f'{got}'))
# ---------------- rev 21 round 3: Codex residuals R1-R3 (20261023T044603Z-codex-rev21-round2-residual-R1-R3-f0fdba45) ----------------
# R1: raw args whitespace is not an argument boundary (Codex's 16th case and two boundary controls)
o = table_case('r1_spaces_sibling_other', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target with spaces/Main.lean\n', L((20, '/fixture/outside')), trees=('/fixture/target with spaces',), locks_=[('other-key', 'other', '/fixture/target')])
res.append(('CXR-R1 spaced target path, other seat locks the sibling prefix /fixture/target -> never other-seat: unknown (argv-ambiguous), no D2', not cue(o) and 'lean=-1/' in o and 'argv-ambiguous' in o and 'other-seat=0' in o, o))
o = table_case('r1_definite_other', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/outside')), trees=('/fixture/target with spaces',), locks_=[('other-key', 'other', '/fixture/target')])
res.append(('CXR-R1-control argv names only the other seat\'s tree, complete argv/cwd, no target mention -> round 5: unknown (outside-unproved), never other-seat, no D2', not cue(o) and 'lean=-1/' in o and 'other-seat=0' in o and 'outside-unproved' in o, o))   # round 4: outside=1 + D2; round 3: other-seat=1
o = table_case('r1_dir_then_space', SH + '20 10 /opt/bin/lake\n', SA + '20 lake build /fixture/target --verbose\n', L((20, '/fixture/outside')))
res.append(('CXR-R1-control the tree dir followed by whitespace (boundary ambiguous) -> unknown (argv-ambiguous), never outside, no D2', not cue(o) and 'lean=-1/' in o and 'argv-ambiguous' in o, o))
# R2: publication validated before closure; cancellation does not reconcile an uncertain effect
def unit_case(name, data):
    r = idle_fx(name); (r / 'checkpoints/me/units/U.json').write_text(json.dumps(dict(unit_id='U', attempt=1, **data))); return idle_run(r)
o = unit_case('r2_closed_unrecognized', dict(execution_state='closed', publication_state='unrecognized-state'))
res.append(('CXI-R2 closed unit with an unrecognized publication state -> OK-IDLE-UNVERIFIED(units:me:U:publication-unknown)', 'OK-IDLE-UNVERIFIED(' in o and 'units:me:U:publication-unknown' in o and 'INTENTIONAL' not in o, o))
o = unit_case('r2_cancelled_pub_unknown', dict(execution_state='closed', publication_state='publication_unknown', cancelled=True))
res.append(('CXI-R2 closed + publication_unknown + cancelled -> OK-IDLE-UNVERIFIED(units:me:U:publication-unknown)', 'OK-IDLE-UNVERIFIED(' in o and 'units:me:U:publication-unknown' in o and 'INTENTIONAL' not in o, o))
o = unit_case('r2_cancelled_running', dict(execution_state='running', publication_state='not_started', cancelled=True))
res.append(('CXI-R2 cancelled but still running -> STALL + PENDING:me:accepted-unfinished:U (cancel does not reconcile work in flight)', 'PENDING:me:accepted-unfinished:U' in o and 'INTENTIONAL' not in o, o))
o = unit_case('r2_closed_not_started', dict(execution_state='closed', publication_state='not_started'))
res.append(('CXI-R2-control closed + not_started -> OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o, o))
o = unit_case('r2_cancelled_planned', dict(execution_state='planned', publication_state='not_started', cancelled=True))
res.append(('CXI-R2-control cancelled planned + not_started -> OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o, o))
o = unit_case('r2_closed_committed', dict(execution_state='closed', publication_state='committed'))
res.append(('CXI-R2-control closed + committed -> OK-INTENTIONAL-IDLE', 'VERDICT OK-INTENTIONAL-IDLE(' in o, o))
# R3: fail-closed critical bindings in the pure reference decision
def strip(d, k): d = dict(d); d.pop(k); return d
for nm, got, want in [
    ('PR-R3 instance missing from BOTH records (None == None must not match) -> drop invalid-record', CR.decide(strip(F0, 'instance'), strip(N0, 'instance')), ('drop', 'invalid-record:first.instance')),
    ('PR-R3 generation missing from BOTH records -> drop invalid-record', CR.decide(strip(F0, 'generation'), strip(N0, 'generation')), ('drop', 'invalid-record:first.generation')),
    ('PR-R3 current instance None -> drop invalid-record', dec(n={'instance': None}), ('drop', 'invalid-record:now.instance')),
    ('PR-R3 pending set missing -> drop invalid-record', CR.decide(dict(F0), strip(N0, 'pending')), ('drop', 'invalid-record:now.pending')),
    ('PR-R3 lifecycle missing -> drop invalid-record', CR.decide(dict(F0), strip(N0, 'lifecycle')), ('drop', 'invalid-record:now.lifecycle')),
    ('PR-R3 outcome missing -> drop invalid-record', CR.decide(strip(F0, 'outcome'), dict(N0)), ('drop', 'invalid-record:first.outcome'))]:
    res.append((nm, tuple(got) == want, f'{got}'))
# ---------------- rev 21 round 4: Codex final check f4b549b8 (checks/codex-rev21-final-20261023T045809Z/argv_controls.py) ----------------
o = table_case('r4_substring_in_one_arg', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/has space /fixture/other/Main.lean\n', L((20, '/fixture/outside')), locks_=[('other-key', 'other', '/fixture/other')])
res.append(('CXR-R4 one target argument containing an other-tree-looking substring -> unknown or target, never other-seat, no D2', not cue(o) and ('lean=-1/' in o or 'lean=1/' in o) and 'other-seat=0' in o, o))
o = table_case('r4_known_other_cwd', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/other')), locks_=[('other-key', 'other', '/fixture/other')])
res.append(('CXR-R4-control cwd under the other seat\'s locked tree -> other-seat=1 (the one positive exclusion), D2', cue(o) and 'other-seat=1' in o, o))
o = table_case('r4_relative_climb', SH + '20 10 /opt/bin/lean\n', SA + '20 lean ../target/Main.lean\n', L((20, '/fixture/outside')))
res.append(('CXR-R4 a relative `../target/...` argument resolving into the target tree from the cwd -> unknown, no D2', not cue(o) and 'lean=-1/' in o, o))   # round 5: reason outside-unproved (the `..` token resolution was removed)
o = table_case('r5_relative_spaces', SH + '20 10 /opt/bin/lean\n', SA + '20 lean ../target with spaces/Main.lean\n', L((20, '/fixture/outside')), trees=('/fixture/target with spaces',))
res.append(('CXR-R5 relative `../target with spaces/Main.lean` (Codex round-4 counterexample) -> unknown (outside-unproved), no D2', not cue(o) and 'lean=-1/' in o and 'outside-unproved' in o and 'outside=0' in o, o))
o = table_case('r5_no_tree', SH + '20 10 /opt/bin/lean\n', SA + '20 lean /fixture/target/Main.lean\n', L((20, '/fixture/target')), trees=(), writes=False)
res.append(('CXR-R5 no tree bound to the peer (no writes dir, work tree or lock), non-editor lean -> unknown (outside-unproved), no D2', not cue(o) and 'lean=-1/' in o and 'outside-unproved' in o, o))
ok = all(p for _, p, _ in res)
for n, p, o in res: print(('PASS' if p else 'FAIL'), n, '|', o[:150])
print('ALL PASS' if ok else 'FAILURES'); sys.exit(0 if ok else 1)
