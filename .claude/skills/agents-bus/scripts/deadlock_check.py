#!/usr/bin/env python3
"""deadlock_check.py (agents-bus rev 22 helper; rev 20 round 3 + process attribution and the intentional-idle verdict) — one-line verdict for a pair of participants.
Read-only; stdlib; exit 0 always. Reads heartbeats, both inboxes (+ done/), both handled records, the bus locks, optional write and compiler visibility.
Usage: python3 -I deadlock_check.py --bus <bus> --me <alias> --peer <alias> [--writes-dir <dir>] [--work-tree <dir>]... [--idle-min 2] [--stale-min 45] [--write-min 20]
Governing statement (rev 21, user ruling 2026-10-23): the observer's job is to make dual idle INTENTIONAL. Dual idle is intentional exactly when nothing
is pending on either side; a STALL is dual quiet with any pending item on either side.
Codes (several may appear):
  OK                       someone is active (or held / due), nothing below applies
  OK-INTENTIONAL-IDLE(<evidence>)   rev 21: both quiet and pending = none, every scoped current observation valid (both heartbeats, both inboxes,
                           both handled records, the locks, the unit journals and checkpoints, the write root, the attribution): inboxes drained,
                           no owed reply, no open unit or accepted work, no held lock, no running work attributed to either seat, no write
  OK-IDLE-UNVERIFIED(<what>)        rev 21: both quiet, no pending item found, but some observation is unavailable (unavailable is never empty) or
                           a message is still in flight (younger than idle-min); never reported as intentional
  STALL-DUAL-QUIET(pending=<n>)     rev 21: both quiet with n pending items; one line `PENDING:<alias>:<kind>:<id>` follows per item (alias = the side
                           that owes it; kinds: unread, unhandled, reply-owed, accepted-unfinished, blocked-reply, blocked, lock, hold, running);
                           accepted-unfinished is read from the CURRENT unit journals checkpoints/<alias>/units/*.json (the authority, SKILL §10)
                           and the checkpoint's accepted_work, units_running and pending_request; only a valid §5 reply in a terminal state
                           answers an awaited request (an info/progress message, a receipt or an unknown outcome answers nothing)
  D1-DUAL-QUIET            both sides quiet (idle/waiting, no known running work) and an ACTIONABLE unread message > idle-min in either inbox
  D2-PEER-QUIET-UNREAD     peer quiet with my ACTIONABLE message(s) unread > idle-min          (cue-eligible)
  D2-PEER-QUIET-UNREAD(heartbeat-unknown:<what>)   rev 20: the peer heartbeat line is in error (missing | unparsable | no-state-token) and the
                           EVIDENCE GATE holds: the peer's handled record is valid, my ACTIONABLE message(s) are unread, the writes dir EXISTS
                           and shows no peer write in the window, `ps` succeeded and shows no compiler attributed to the peer, no hold or future
                           due time (cue-eligible; replaces that UNKNOWN-heartbeat code). Any gate input unavailable -> UNKNOWN stays, no D1/D2/D3a.
                           The gate applies to every heartbeat-error line, also when its state token is readable (e.g. an unparsable
                           timestamp before `idle`).
  D3a-REPLY-AVAILABLE-UNREAD  peer waits on a request I answered SUBSTANTIVELY (state done|accepted|blocked, the strongest non-superseded reply; a later receipt never replaces it) and that reply is unread; peer quiet, no hold  (cue-eligible)
  D3b-REPLY-OWED-BY-ME / D3b-REQUEST-UNHANDLED-BY-ME   the substantive reply is still owed by me (wakes me, never cues)
  D4-PEER-SILENT(suspected-stall)  heartbeat > stale-min AND observed no writes AND observed no compiler;  D4?-VISIBILITY-UNKNOWN when visibility is missing (never death)
  D5-I-OWE                 an unhandled message > idle-min in my inbox (wakes me)
  HOLD-PEER-EXPLICIT / HOLD-PEER-FUTURE-DUE   peer's heartbeat declares a hold or a future due time: nothing is cue-eligible
  UNKNOWN-<what>           a record could not be read with a known schema (heartbeat, handled record, process attribution): reported, never inferred
  VOCAB-DEFECT:<alias>:<token>   rev 20: the heartbeat state token is outside  active | idle | waiting:<id> | blocked:<id-or-reason> | retiring;
                           it is read as idle for cue purposes, except that a token declaring a hold (a held/hold segment) stays a hold
Heartbeat classes (rev 20): active = not quiet; idle, waiting:<id>, blocked:<x>, retiring and every out-of-vocabulary token = quiet (subject to holds,
  future due times and known running work); a token with a held/hold segment (e.g. held-for-consensus, blocked:user-hold) = held. The facts end with
  'class peer:<c> me:<c>'.
Process attribution (rev 21, O4): a process is the PEER's running work only if (a) the basename of its executable (`ps -o comm`) is `lean` or `lake`;
  (b) a location of it — its cwd (lsof) or a file path in its argv (a `file://` URI or an absolute path, e.g. the file a `lean` worker compiles;
  round 2: also matched textually in the raw args so that a path with spaces is found; round 3: raw whitespace is no argument boundary, so a
  match followed by whitespace, a split token or a prefix of a competing longer match is only possible evidence, never ownership; round 4:
  raw argv text never EXCLUDES — only a cwd under another seat's locked tree is positive other-seat evidence; round 5: a process not
  retained by a cwd under the tree or a definite target mention, and not excluded by (c) or another seat's cwd, is UNKNOWN) — lies
  under a tree BOUND to the peer: the --writes-dir, each --work-tree, and the resource of every bus lock whose OWNER alias is the peer (a resource named
  `.lake` stands for its package root, the parent directory); a location under a tree locked by ANOTHER seat makes it that seat's, never the peer's;
  (c) it is not an editor/LSP worker: neither it nor a lean/lake ancestor carries an LSP entry point (`lean --server`, `lean --worker`, `lake ... serve`),
  and its nearest ancestor that is not lean/lake is not an editor host (executable basename containing `Code Helper` or `Electron`); (d) a process is
  EXCLUDED only on positive evidence (round 2, Codex F1; round 5: exactly two exclusions remain): an established editor/LSP finding, or a cwd
  under another seat's locked tree; everything not retained as the side's work — including complete argv and cwd with no target mention, and a
  side with no bound tree — is UNKNOWN (outside-unproved); missing argv (or a failed args listing), an unavailable cwd that leaves another seat's tree possible, a missing parent, an
  unparsable or failed re-list, unreadable locks, an unparsable lean/lake line or a plausible lean/lake row seen only in the args listing make the
  visibility UNKNOWN (-1), reported as UNKNOWN-attr:<reason>, and keep rev 20's reading (known running work, no cue); a failed comm listing keeps
  rev 20's -1. Only a well-formed re-list omitting a candidate proves it vanished. Facts: lean=<attributed>/<seen> attr:<rule>;<counts>.
Sender identity (rev 22, BUS-04): a message is <alias>'s exactly when its header carries one well-formed `from: <alias>` line and its file-name
  id YYYYMMDDTHHMMSSZ-<from>-<slug>-<8hex> agrees (`claude` never matches a `claude-paper4` record; the subject/slug confers nothing); this
  holds for the inbox listings, the 're' thread indexes (inbox and done/) and so for every supersession, reply and pending consumer. A record
  whose header is unreadable, lacks `from:`, is malformed or disagrees with the id is UNKNOWN-sender:<dir>:<reason> (or UNKNOWN-msg-read:<dir>)
  when it may be the alias's (id-segment fallback), and keeps the idle verdict unverified; it is never counted for, or silently dropped from, a side.
Actionability of an unread message (Codex rev-17 amendment 1; rev-20 round 2 precedence): it is NOT in the peer's handled record, it is NOT SUPERSEDED in its 're:' thread (only a LATER message of mine with the same 're:' whose state is not `received` and ranks at least as high supersedes it: received 0 < accepted / no state 1 < blocked = done 2 < cancelled = superseded = retired 3; a bare receipt never supersedes), it is not cancelled/superseded by header, and its age exceeds idle-min.
"""
import json, os, re, sys, time, subprocess, pathlib, calendar, urllib.parse, datetime
args = sys.argv[1:]
def sopt(name, default=None): return args[args.index(name) + 1] if name in args else default
def mopt(name): return [args[i + 1] for i, a in enumerate(args) if a == name and i + 1 < len(args)]
def opt(name, default): return float(args[args.index(name) + 1]) if name in args else default
if not (sopt('--bus') and sopt('--me') and sopt('--peer')):
    sys.exit('usage: deadlock_check.py --bus <bus> --me <alias> --peer <alias> [--writes-dir <dir>] [--work-tree <dir>]... [--idle-min N] [--stale-min N] [--write-min N]')
B = pathlib.Path(sopt('--bus')).resolve(); ME, PEER = sopt('--me'), sopt('--peer')
WDIR = pathlib.Path(sopt('--writes-dir')).resolve() if sopt('--writes-dir') else None
IDLE_MIN, STALE_MIN, WRITE_MIN = opt('--idle-min', 2), opt('--stale-min', 45), opt('--write-min', 20)
now = time.time(); unknown = []
TS_RE = re.compile(r'(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(\.\d{1,9})?(Z|[+-]\d{2}:\d{2})\Z')
def parse_utc(ts):
    """rev 21 round 1b: RFC 3339 date-time with optional fractional seconds and either `Z` or a numeric offset +-HH:MM (the form admin.py and
    Codex's heartbeat write, e.g. 2026-10-23T03:54:11.639779+00:00) -> UTC epoch seconds; timezone-aware, no mktime, identical on 3.10 and
    newer (no fromisoformat digit-count differences). Anything else (no offset, a space separator, out-of-range fields) -> None (unparsable)."""
    m = TS_RE.match(ts or '')
    if not m: return None
    y, mo, d, h, mi, se = (int(x) for x in m.groups()[:6]); frac, tz = m.group(7), m.group(8)
    try: datetime.datetime(y, mo, d, h, mi, se)   # range check only (rejects 2026-13-40T25:61:61Z)
    except ValueError: return None
    off = 0
    if tz != 'Z':
        oh, om = int(tz[1:3]), int(tz[4:6])
        if oh > 23 or om > 59: return None
        off = (1 if tz[0] == '+' else -1) * (oh * 3600 + om * 60)
    return calendar.timegm((y, mo, d, h, mi, se, 0, 0, 0)) - off + (float(frac) if frac else 0.0)
HOLD_SEG = re.compile(r'(?:^|[:_.-])(?:held|hold)(?:$|[:_.-])')   # rev 20: a hold is a whole segment (blocked:threshold is not a hold)
defects = []
def classify(st):
    """rev 20 vocabulary: (class, wait id, in_vocabulary). Precedence: waiting:<id> > explicit hold > the vocabulary > out-of-vocabulary = idle."""
    if st.startswith('waiting:') and len(st) > 8: return 'waiting', st[8:], True
    in_vocab = st in ('active', 'idle', 'retiring') or (st.startswith('blocked:') and len(st) > 8)
    if HOLD_SEG.search(st): return 'held', None, in_vocab
    if st in ('active', 'idle', 'retiring'): return st, None, True
    if in_vocab: return 'blocked', None, True
    return 'idle', None, False
def hb(alias):
    p = B / 'heartbeat' / alias
    try: lines = p.read_text().split('\n')
    except Exception:
        unknown.append(f'heartbeat:{alias}:missing'); return {'state': 'unknown', 'raw': 'missing', 'age_min': None, 'wait': None, 'due': None, 'record': 'missing'}
    parts = lines[0].split(); t = parse_utc(parts[0]) if parts else None; record = None
    if t is None: unknown.append(f'heartbeat:{alias}:unparsable'); record = 'unparsable'
    if len(parts) > 2:
        st = parts[2]; base, wait, ok = classify(st)
        if not ok: defects.append(f"VOCAB-DEFECT:{alias}:{re.sub(r'[^A-Za-z0-9:._-]', '_', st)[:60]}")
    else:
        st, base, wait = 'no-state-token', 'unknown', None
        if record is None: unknown.append(f'heartbeat:{alias}:no-state-token'); record = 'no-state-token'
    due = None
    m = re.search(r'\b(?:due|next-due|next_due)[:=]\s*(\d{8}T\d{6}Z)', '\n'.join(lines))
    if m: due = parse_utc(m.group(1)[:4]+'-'+m.group(1)[4:6]+'-'+m.group(1)[6:11]+':'+m.group(1)[11:13]+':'+m.group(1)[13:])
    return {'state': base, 'raw': st, 'age_min': (now - t) / 60 if t else None, 'wait': wait, 'due': due, 'record': record}
def handled_set(alias):
    p = B / 'checkpoints' / alias / 'handled.json'
    try: d = json.load(open(p))
    except Exception:
        unknown.append(f'handled:{alias}:missing-or-invalid'); return None
    if isinstance(d, list): return set(x for x in d if isinstance(x, str))
    if isinstance(d, dict) and isinstance(d.get('handled_ids'), list): return set(d['handled_ids'])
    unknown.append(f'handled:{alias}:unknown-schema'); return None
OBS = []   # rev 21 round 2 (F3): observations that failed (an inbox missing or unreadable, a message unreadable): unavailable, never empty
def obs(what):
    if what not in OBS: OBS.append(what)
ID_HEAD = re.compile(r'\d{8}T\d{6}Z-'); ALIAS_OK = re.compile(r'[A-Za-z0-9][A-Za-z0-9_.-]{0,63}\Z')   # SKILL identifier rule
def who(f):
    """rev 22 (BUS-04): the EXACT sender of one message file = its `from:` header, never a fragment of the file name or the subject/slug.
    Returns (headers, sender, reason, possible). sender is the alias when the header block carries exactly one well-formed `from:` line and
    the file-name id YYYYMMDDTHHMMSSZ-<from>-<slug>-<8hex> agrees with it (the id continues with exactly `<from>-` after the timestamp).
    Otherwise sender is None and reason is unreadable | from-missing | from-malformed | from-inconsistent: the identity is UNKNOWN, and
    possible(alias) says whether the record may still be that alias's (the id-segment fallback: the id continues with `<alias>-` after the
    timestamp, or the id has no timestamp form; for a malformed or inconsistent header also an alias the header names)."""
    m = ID_HEAD.match(f.name); seg = f.name[m.end():] if m else None
    def id_says(a): return seg is None or seg.startswith(a + '-')
    try: head = f.read_text(errors='replace').split('\n\n', 1)[0]
    except Exception: return {}, None, 'unreadable', id_says
    lines = [l for l in head.split('\n') if ':' in l]
    h = {k.strip().lower(): v.strip() for k, v in (l.split(':', 1) for l in lines)}
    froms = [v.strip() for k, v in (l.split(':', 1) for l in lines) if k.strip().lower() == 'from']
    if not froms: return h, None, 'from-missing', id_says
    if len(froms) != 1 or not ALIAS_OK.match(froms[0]): return h, None, 'from-malformed', lambda a: a in froms or id_says(a)
    if seg is None or not seg.startswith(froms[0] + '-'): return h, None, 'from-inconsistent', lambda a: a == froms[0] or id_says(a)
    return h, froms[0], None, None
def by_sender(f, label, frm):
    """rev 22: (headers, keep) for a listing filtered on sender frm (None = every sender). A record whose identity is unknown but may be
    frm's is reported (msg-read:<dir> for an unreadable file, else sender:<label>:<reason>) and kept out: UNKNOWN, never silently dropped,
    never attributed by name."""
    h, s, why, possible = who(f)
    if s is not None: return h, frm is None or s == frm
    if frm is None or possible(frm): obs(f'msg-read:{f.parent.name}' if why == 'unreadable' else f'sender:{label}:{why}')
    return h, False
def md_files(d, label, required):
    """the *.md files of one inbox directory through an error-reporting listing (round 2 F3): a required directory that is missing, or any
    directory that cannot be listed, is recorded as unavailable (and returns []), never read as an empty inbox; a missing done/ is empty."""
    try:
        with os.scandir(d) as it: names = sorted(e.name for e in it if e.name.endswith('.md') and not e.name.startswith('.'))
    except FileNotFoundError:
        if required: obs(f'inbox:{label}:missing')
        return []
    except OSError: obs(f'inbox:{label}:unreadable'); return []
    return [d / n for n in names]
def listing(alias, frm=None):
    d = B / 'inbox' / alias; out = []
    for f in md_files(d, alias, True):
        h, keep = by_sender(f, alias, frm)
        if not keep: continue
        try: age = (now - f.stat().st_mtime) / 60
        except OSError: obs(f'msg-read:{alias}'); continue
        out.append({'id': f.stem, 'age': age, 'h': h, 'path': f})
    return out
my_handled = handled_set(ME); peer_handled = handled_set(PEER)
mine_at_peer = listing(PEER, frm=ME); theirs_at_me = listing(ME, frm=PEER)
# supersession (R3, rev-20 round 2 F2): the messages of mine in each 're' thread, counting archived successors in done/;
# a later message supersedes an earlier one only if it is not a bare receipt and its state ranks at least as high
RANK = {'received': 0, 'accepted': 1, 'blocked': 2, 'done': 2, 'cancelled': 3, 'superseded': 3, 'retired': 3}
def rank(h): return RANK.get(h.get('state', ''), 1)
def thread_index(author, box):
    """rev 21: the 're' threads of <author>'s messages in inbox/<box> and its done/ (rev 20's `threads` = thread_index(ME, PEER))."""
    t = {}
    for d, req in ((B / 'inbox' / box, True), (B / 'inbox' / box / 'done', False)):
        for f in md_files(d, box if req else f'{box}/done', req):
            h, keep = by_sender(f, box if req else f'{box}/done', author)
            if not keep: continue
            r = h.get('re')
            if r: t.setdefault(r, []).append({'id': f.stem, 'rank': rank(h), 'receipt': h.get('state') == 'received', 'state': h.get('state', ''),
                                             'type': h.get('type', ''), 'inbox': d == B / 'inbox' / box})
    return t
threads = thread_index(ME, PEER)
def superseded(mid, h):
    return any(x['id'] > mid and not x['receipt'] and x['rank'] >= rank(h) for x in threads.get(h.get('re'), ()))
def actionable_mine(m, age_gate=True):
    if m['h'].get('state') == 'received': return False   # R1: a receipt asks nothing of the peer; never a cue reason
    if peer_handled is not None and m['id'] in peer_handled: return False
    r = m['h'].get('re')
    if r and superseded(m['id'], m['h']): return False
    if m['h'].get('state') in ('cancelled', 'superseded', 'retired'): return False
    return m['age'] > IDLE_MIN if age_gate else True
def actionable_theirs(m, age_gate=True):
    if my_handled is not None and m['id'] in my_handled: return False
    if m['h'].get('state') in ('cancelled', 'superseded', 'retired'): return False
    return m['age'] > IDLE_MIN if age_gate else True
hc, hm = hb(PEER), hb(ME)
unknown.extend(o for o in OBS if o not in unknown)
def count_recent_writes(root):
    """rev 20 round 3 (F1 residual): an ERROR-REPORTING walk. Path.rglob silently skips directories it cannot list, so an unreadable root or
    subtree looked like 'zero writes'. Here every os.scandir listing (the root and every descendant directory) and every entry type/stat
    call is checked: any OSError (PermissionError included) makes the whole observation unavailable (-1), never a partial count.
    Symlinks are neither followed nor counted (the walk never leaves the root)."""
    n, stack = 0, [root]
    while stack:
        d = stack.pop()
        try:
            with os.scandir(d) as it: entries = list(it)
        except OSError: return -1
        for e in entries:
            try:
                if e.is_symlink(): continue
                if e.is_dir(follow_symlinks=False): stack.append(e.path)
                elif e.is_file(follow_symlinks=False) and (now - e.stat(follow_symlinks=False).st_mtime) < WRITE_MIN * 60: n += 1
            except OSError: return -1
    return n
recent_writes = -1   # -1 = unavailable: no --writes-dir, a write root that does not exist as a directory, or ANY listing/stat failure in the walk (F1)
if WDIR is not None and WDIR.is_dir():
    try: recent_writes = count_recent_writes(WDIR)
    except Exception: recent_writes = -1
# ---------------- rev 21: bus locks (bound trees, pending locks) ----------------
def tree_forms(res):
    """the textual forms of one bound tree: its absolute path as given and its realpath; a resource named `.lake` stands for its package root."""
    out = set()
    for p in (os.path.abspath(res), os.path.realpath(res)):
        out.add(os.path.dirname(p) if os.path.basename(p) == '.lake' else p)
    return tuple(sorted(out))
def read_locks():
    """{key: (alias, resource)} of the bus locks and whether every lock was readable. A missing locks/ directory = no lock (known);
    an unreadable directory, OWNER or resource = unknown (ok False)."""
    d = B / 'locks'
    if not d.exists(): return {}, True
    try:
        with os.scandir(d) as it: entries = [e for e in it if e.is_dir(follow_symlinks=False)]
    except OSError: return {}, False
    try: bindings = json.loads((B / 'bindings.json').read_text()).get('keys', {})
    except Exception: bindings = {}
    out, ok = {}, True
    for e in entries:
        try:
            owner = json.loads((pathlib.Path(e.path) / 'OWNER').read_text()); alias = owner['alias']
            res = owner.get('resource') or bindings[e.name]['resource']
            if not isinstance(alias, str) or not isinstance(res, str): raise ValueError
        except Exception: ok = False; continue
        out[e.name] = (alias, res)
    return out, ok
locks, locks_ok = read_locks()
if not locks_ok: unknown.append('locks:unreadable')
def trees_of(alias, extra=()):
    return [tree_forms(t) for t in extra] + [tree_forms(r) for a, r in locks.values() if a == alias]
def other_trees(alias): return [tree_forms(r) for a, r in locks.values() if a != alias]
PEER_TREES = trees_of(PEER, ([sopt('--writes-dir')] if WDIR is not None else []) + mopt('--work-tree')); ME_TREES = trees_of(ME)
def under(p, root): return p == root or p.startswith(root.rstrip('/') + '/')
# ---------------- rev 21: process attribution (O4; round 2: missing data is never exclusion evidence) ----------------
LSP = {'lean': ('--server', '--worker'), 'lake': ('serve',)}
PLAUSIBLE = re.compile(r'^\S*?(?:^|/)(?:lean|lake)(?:\s|$)')
def ps_table(fields):
    r = subprocess.run(['ps', '-axww', '-o', fields], capture_output=True, text=True)
    if r.returncode != 0: raise OSError('ps exit %d' % r.returncode)
    return r.stdout.splitlines()
def proc_snapshot():
    """pid -> {ppid, comm, args}. The comm table failing raises (a total listing failure, rev 20's -1). Round 2: the args table failing
    keeps every row of the comm table with args None (unknown), and returns (procs, unparsable lean/lake comm lines, unparsable lean/lake
    args lines, plausible lean/lake args rows whose pid the comm table lacks, args_failed): a compiler seen only in the args table is
    reported, never dropped."""
    procs, bad_c, bad_a, late, args_failed = {}, 0, 0, 0, False
    for line in ps_table('pid=,ppid=,comm='):
        f = line.split(None, 2)
        try: pid, ppid = int(f[0]), int(f[1]); comm = f[2] if len(f) > 2 else ''
        except (ValueError, IndexError):
            if re.search(r'\b(lean|lake)\b', line): bad_c += 1
            continue
        procs[pid] = {'ppid': ppid, 'comm': comm, 'args': None}
    try: rows = ps_table('pid=,args=')
    except Exception: rows, args_failed = [], True
    for line in rows:
        f = line.split(None, 1)
        try: pid = int(f[0])
        except (ValueError, IndexError):
            if re.search(r'\b(lean|lake)\b', line): bad_a += 1
            continue
        a = f[1] if len(f) > 1 else ''
        if pid in procs: procs[pid]['args'] = a
        elif PLAUSIBLE.search(a): late += 1           # appeared between the two listings: identity unknown, not absent
    return procs, bad_c, bad_a, late, args_failed
def kind(p): b = os.path.basename(p['comm'].rstrip()); return b if b in ('lean', 'lake') else None
def lsp_marked(p):
    k = kind(p); toks = (p['args'] or '').split()
    return k is not None and any(t in toks for t in LSP[k])
def editor(pid, procs):
    """True = an editor/LSP worker (positively established), False = not, None = undecidable: an ancestor missing from the table, an
    ancestor's args unknown, or (round 2) the process's own args unknown without a positive editor finding up the chain."""
    p = procs[pid]; own_known = p['args'] is not None
    if own_known and lsp_marked(p): return True
    seen = {pid}; q = p['ppid']; res = None
    while True:
        if q in (0, 1): res = False; break                 # reached launchd/kernel through lean/lake ancestors only: no editor host
        a = procs.get(q)
        if a is None or q in seen: res = None; break
        if kind(a):
            if a['args'] is None: res = None; break
            if lsp_marked(a): return True
            seen.add(q); q = a['ppid']; continue
        b = os.path.basename(a['comm']); res = 'Code Helper' in b or 'Electron' in b; break   # nearest non-lean/lake ancestor
    if res is True: return True
    return res if own_known else None
def argv_paths(p):
    """realpaths of the whitespace-free absolute/`file://` tokens of argv (symlink-resolving). Round 3 (R1): a split token is never an
    established argument (raw `ps -o args=` text has no argv boundaries), so these realpaths are only POSSIBLE locations: they can keep a
    process unknown, never establish target or other-seat ownership."""
    out = []
    for t in (p['args'] or '').split()[1:]:
        if t.startswith('file://'): t = urllib.parse.unquote(urllib.parse.urlparse(t).path)
        if t.startswith('/'): out.append(os.path.realpath(t))
    return out
def args_occurrences(args, sides):
    """round 3 (R1): textual occurrences of the tree forms in the raw args text, per side ('own' | 'other'), each DEFINITE or POSSIBLE.
    An occurrence starts at the text start, after whitespace, after `file://` or after a quote. It is DEFINITE when the form is followed by
    `/` (a path under the tree), the text end or a quote; followed by whitespace it is only POSSIBLE (whitespace may lie inside a path), except
    for a percent-encoded `file://` URI, which ends at whitespace. An occurrence that is a prefix of a longer occurrence of the competing side
    at the same start is only POSSIBLE: a split prefix never beats a more specific match and is never positive evidence."""
    occ = []
    for side, forms_list in sides.items():
        for fs in forms_list:
            for f in fs:
                f = f.rstrip('/') or '/'
                for g, uri_only in ((f, False), (urllib.parse.quote(f), True)):
                    if uri_only and g == f: continue
                    pre = r'file://' if uri_only else r'(?:^|(?<=\s)|(?<=file://)|(?<=["\']))'
                    for m in re.finditer(pre + re.escape(g) + r'(?=(/|\s|$|["\']))', args):
                        nxt = m.group(1); s0 = m.end() - len(g)
                        occ.append([s0, m.end(), side, nxt in ('/', '', '"', "'") or (uri_only and nxt.isspace())])
    for o in occ:
        if any(q[2] != o[2] and q[0] == o[0] and q[1] > o[1] for q in occ): o[3] = False
    return occ
def cwds(pids):
    """pid -> cwd for the given pids via one lsof call; (map, reason or None, vanished). Pids without a result are re-listed: only a
    well-formed re-list that omits a pid proves it vanished (round 2 F1.3: an unparsable or failed re-list keeps it, unknown)."""
    if not pids: return {}, None, set()
    try: r = subprocess.run(['lsof', '-a', '-d', 'cwd', '-Fpn', '-p', ','.join(map(str, sorted(pids)))], capture_output=True, text=True)
    except Exception: return {}, 'lsof-unavailable', set()
    got, cur = {}, None
    for line in r.stdout.splitlines():
        if line.startswith('p'):
            try: cur = int(line[1:])
            except ValueError: cur = None
        elif line.startswith('n') and cur is not None: got[cur] = os.path.realpath(line[1:])
    missing = set(pids) - set(got); vanished = set(); relist_bad = False
    if missing:
        try:
            rr = subprocess.run(['ps', '-o', 'pid=', '-p', ','.join(map(str, sorted(missing)))], capture_output=True, text=True)
            lines = [l.strip() for l in rr.stdout.splitlines() if l.strip()]
            if rr.returncode in (0, 1) and all(l.isdigit() for l in lines) and (rr.returncode == 0 or not lines):
                vanished = missing - {int(l) for l in lines}
            else: relist_bad = True
        except Exception: relist_bad = True
    left = missing - vanished
    reason = None if not left else ('relist-unparsable' if relist_bad else ('lsof-failed' if r.returncode != 0 and not got else 'lsof-no-cwd'))
    return got, reason, vanished
def attribute():
    """(attributed to peer | -1, attributed to me | -1, seen, counts dict, reason or None, unattributable_seen). Round 2: a lean/lake
    process is excluded only on positive evidence (an established editor/LSP finding, a location under another seat's locked tree, or
    complete argv and cwd both outside the side's trees); missing args, cwd, ancestry or cessation evidence leaves it unknown (counted)."""
    try: procs, bad_c, bad_a, late, args_failed = proc_snapshot()
    except Exception: return -1, -1, None, {}, 'ps-failed', False
    bad = bad_c or bad_a or late   # an unparsable or unmatched line naming lean/lake: that process cannot be attributed
    cands = [pid for pid, p in procs.items() if kind(p)]
    c = {'editor': 0, 'outside': 0, 'other-seat': 0, 'target': 0, 'mine': 0, 'unknown': 0, 'vanished': 0}
    reasons = (['ps-unparsable'] if (bad_c or bad_a) else []) + (['args-table-failed'] if args_failed else []) + (['args-only-candidate'] if late else [])
    ed = {pid: editor(pid, procs) for pid in cands}
    need = [pid for pid in cands if ed[pid] is not True and (PEER_TREES or ME_TREES)]
    cw, why, vanished = cwds(need)
    unk_peer = unk_me = 0; peer_n = me_n = 0
    for pid in cands:
        if ed[pid] is True: c['editor'] += 1; continue
        if pid in vanished: c['vanished'] += 1; continue
        p = procs[pid]; args_known = p['args'] is not None; cwd_known = pid in cw
        cwd = cw.get(pid); toks = argv_paths(p)
        def under_any(l, forms_list): return any(under(l, f) for fs in forms_list for f in fs)
        def side(own, alias):
            """round 3/4/5 (R1): (True | False | None, reason). Exactly two positive exclusions exist: the editor/LSP rule (c), applied
            before this call, and a cwd (lsof) under another seat's locked tree. Positive retention: a cwd under the side's tree or a
            definite raw-text occurrence of it. Raw `ps -o args=` text has no argument boundaries (macOS ps gives no structured argv), so
            argv evidence never excludes and the absence of a recognized target mention proves nothing (round 5): every other case is
            UNKNOWN (None), which gates the cue."""
            if not locks_ok: return None, 'locks-unreadable'
            oth = other_trees(alias)
            if cwd_known and under_any(cwd, oth): return False, None   # positive exclusion (2): another seat's locked tree
            if not own: return None, 'outside-unproved'           # round 5: no tree bound to this side proves no exclusion either
            occ = args_occurrences(p['args'], {'own': own, 'other': oth}) if args_known else []
            own_def = any(o[2] == 'own' and o[3] for o in occ); oth_def = any(o[2] == 'other' and o[3] for o in occ)
            own_pos = own_def or any(o[2] == 'own' for o in occ) or any(under_any(t, own) for t in toks)
            oth_pos = oth_def or any(o[2] == 'other' for o in occ) or any(under_any(t, oth) for t in toks)
            if (cwd_known and under_any(cwd, own)) or own_def:
                if oth_pos: return None, 'argv-ambiguous'         # a competing interpretation names another seat's tree
                if oth and not (args_known and cwd_known): return None, 'other-seat-ambiguous'
                return True, None
            if not args_known: return None, 'args-missing'
            if not cwd_known: return None, (why or 'cwd-unknown')
            if own_pos: return None, 'argv-ambiguous'             # only a possible (boundary-ambiguous) mention of the side's tree
            return None, 'outside-unproved'                       # round 5: no recognized target mention is not outside evidence
        (bp, wp), (bm, wm) = side(PEER_TREES, PEER), side(ME_TREES, ME)
        def res(b, w):
            if b is False: return False, None
            if b is True: return (True, None) if ed[pid] is False else (None, 'chain-unknown' if p['args'] is not None else 'args-missing')
            return None, w
        (rp, wp), (rm, wm) = res(bp, wp), res(bm, wm)
        if rp is True: peer_n += 1; c['target'] += 1
        elif rm is True: me_n += 1; c['mine'] += 1
        elif rp is None or rm is None:
            c['unknown'] += 1; unk_peer += rp is None; unk_me += rm is None; reasons += [w for w in (wp, wm) if w]
        elif cwd_known and under_any(cwd, other_trees(PEER) + other_trees(ME)): c['other-seat'] += 1   # round 4: cwd only, never raw argv text
        else: c['outside'] += 1
    seen = len(cands) + max(bad_c, bad_a) + late
    reason = ','.join(sorted(set(reasons))) or None
    return (-1 if (unk_peer or bad) else peer_n), (-1 if (unk_me or bad) else me_n), seen, c, reason, bool(unk_peer or bad)
lean, lean_me, lean_seen, attr_counts, attr_reason, attr_unknown_seen = attribute()
if attr_reason: unknown.append('attr:' + attr_reason)
def substantive_reply(req_id, th=None):
    """the strongest NON-SUPERSEDED message of the replier with re: req_id (inbox/<box> or its done/), ties to the newest; a later bare receipt
    never replaces a substantive reply (F2: a weaker receipt never regresses the recorded state); returns (state, unread) or None.
    rev 21: th selects the thread index (default: mine at the peer); `unread` is decided against the reader's handled record."""
    th = threads if th is None else th; reader = peer_handled if th is threads else my_handled
    live = [x for x in th.get(req_id, ()) if not any(y['id'] > x['id'] and not y['receipt'] and y['rank'] >= x['rank'] for y in th[req_id])]
    if not live: return None
    best = max(live, key=lambda x: (0 if x['receipt'] else x['rank'], x['id']))
    unread = best['inbox'] and not (reader is not None and best['id'] in reader)   # R2: handled => not unread
    return (best['state'], unread)
verdicts = []
old_mine = [m for m in mine_at_peer if actionable_mine(m)]
old_theirs = [m for m in theirs_at_me if actionable_theirs(m)]
peer_running = (recent_writes > 0) or (lean > 0) or attr_unknown_seen   # rev 21: an unattributable lean/lake process stays known running work (rev 20 counted it)
peer_hold = hc['state'] == 'held' or (hc['due'] is not None and hc['due'] > now)
QUIET = ('idle', 'waiting', 'blocked', 'retiring')   # rev 20: every vocabulary state but active (out-of-vocabulary tokens arrive here as idle)
me_quiet = hm['state'] in QUIET + ('held',)
# rev 20 (C1b, round 2 F1): a heartbeat line in error (missing | unparsable | no-state-token) is quiet ONLY through the evidence gate:
# a valid peer handled record, an existing write root observed with zero peer writes, a successful `ps` with zero compiler processes, no hold.
# An unavailable input (-1, None) is unknown, never zero. The gate covers a readable state token on an unparsable line too.
hb_error = hc['record'] is not None
evidence_ok = peer_handled is not None and recent_writes == 0 and lean == 0 and not peer_hold
if hb_error: peer_quiet = hc['state'] in QUIET + ('unknown',) and evidence_ok
else: peer_quiet = hc['state'] in QUIET and not peer_running and not peer_hold
if hc['state'] == 'held': verdicts.append('HOLD-PEER-EXPLICIT')
if hc['due'] is not None and hc['due'] > now: verdicts.append('HOLD-PEER-FUTURE-DUE')
if peer_quiet and me_quiet and (old_mine or old_theirs): verdicts.append('D1-DUAL-QUIET')
if peer_quiet and old_mine:
    verdicts.append('D2-PEER-QUIET-UNREAD' + (f"(heartbeat-unknown:{hc['record']})" if hb_error else ''))
    if hb_error: unknown.remove(f"heartbeat:{PEER}:{hc['record']}")   # reported inside the D2 code instead (D2, not UNKNOWN)
if hc['wait']:
    r = substantive_reply(hc['wait'])
    if r and r[0] in ('done', 'accepted', 'blocked'):
        if r[1] and peer_quiet: verdicts.append('D3a-REPLY-AVAILABLE-UNREAD')
        elif r[1]: verdicts.append('D3a-REPLY-UNREAD(peer-busy-or-held)')
    else:
        verdicts.append('D3b-REPLY-OWED-BY-ME' if (my_handled is not None and hc['wait'] in my_handled) else 'D3b-REQUEST-UNHANDLED-BY-ME')
if hc['age_min'] is not None and hc['age_min'] > STALE_MIN:
    if recent_writes == -1 or lean == -1: verdicts.append('D4?-VISIBILITY-UNKNOWN')
    elif recent_writes == 0 and lean == 0: verdicts.append('D4-PEER-SILENT(suspected-stall)')
if old_theirs: verdicts.append('D5-I-OWE')
# ---------------- rev 21: intentional idle vs stall (user ruling 2026-10-23) ----------------
# Evaluated only when both sides are quiet in rev 20's sense (peer holds and future due times never reach here). Pending items are read from the
# CURRENT records: actionable unread/unhandled messages (rev-20 actionability); an awaited request (a `waiting:<id>` heartbeat or a checkpoint's
# pending_request) without a valid terminal reply; the unit journals checkpoints/<alias>/units/*.json, the authority for accepted work (SKILL §10;
# round 2 F2: no waiting heartbeat is not no accepted work); a checkpoint's accepted_work/units_running; a `blocked:<x>` heartbeat; held bus
# locks; my own hold; running work attributed to either seat. Archived history (done/) is not mined for open requests. OK-INTENTIONAL-IDLE needs
# every scoped observation valid (round 2 F3): both heartbeats, both inboxes, both handled records, the locks, the journals, the write root and the
# attribution; an unavailable one gives OK-IDLE-UNVERIFIED(<what>), never "empty".
pending, unverified = [], []
VALID_REPLY = {'received', 'accepted', 'blocked', 'done', 'cancelled', 'superseded', 'retired'}   # §5 reply states
TERMINAL = ('done', 'cancelled', 'superseded', 'retired')
def owed(replier, req, th):
    """round 2 F4: only a VALID correlated reply (type reply, a §5 state) answers a request; an info/progress message, a reply without a
    recognized state or an unknown outcome answers nothing. Strongest non-superseded valid reply: terminal -> closed, blocked -> blocked-reply,
    accepted -> accepted-unfinished, received or none -> reply-owed."""
    xs = [x for x in th.get(req, ()) if x.get('type') == 'reply' and x['state'] in VALID_REPLY]
    live = [x for x in xs if not any(y['id'] > x['id'] and not y['receipt'] and y['rank'] >= x['rank'] for y in xs)]
    best = max(live, key=lambda x: (0 if x['receipt'] else x['rank'], x['id'])) if live else None
    st = best['state'] if best else None
    if st in TERMINAL: return
    kind_ = {'blocked': 'blocked-reply', 'accepted': 'accepted-unfinished'}.get(st, 'reply-owed')
    pending.append(f'PENDING:{replier}:{kind_}:{req}')
EXEC_OPEN = {'planned', 'launch_pending', 'running', 'candidate_ready', 'validated', 'launch_unknown', 'effect_unknown', 'failed', 'cancel_requested'}
IN_FLIGHT = {'launch_pending', 'running', 'launch_unknown', 'effect_unknown', 'cancel_requested'}   # cancellation never reconciles these
PUB_STATES = {'not_started', 'prepared', 'publishing', 'committed', 'publication_unknown'}           # §10 publication states
PUB_SETTLED = {'not_started', 'committed'}; PUB_OPEN = {'prepared', 'publishing'}
def journals(alias, other, th_other):
    """round 2 F2: the alias's current unit journal and checkpoint. Missing = none (known); unreadable/unparsable/unsupported = unverified."""
    ud = B / 'checkpoints' / alias / 'units'; latest = {}
    try:
        with os.scandir(ud) as it: files = sorted(e.path for e in it if e.name.endswith('.json'))
    except FileNotFoundError: files = []
    except OSError: unverified.append(f'units:{alias}'); files = []
    for f in files:
        try:
            d = json.loads(pathlib.Path(f).read_text()); uid = str(d.get('unit_id') or pathlib.Path(f).stem); att = int(d.get('attempt', 1))
        except Exception: unverified.append(f'units:{alias}:{pathlib.Path(f).stem}'); continue
        if uid not in latest or att >= latest[uid][0]: latest[uid] = (att, d)
    for uid, (att, d) in sorted(latest.items()):
        # round 3 (R2): the publication state is validated BEFORE closure or cancellation settles a unit; an unrecognized or unknown
        # publication is unverified, a publication in progress is pending, and cancellation/supersession settles only a unit with no
        # effect in flight (an uncertain effect is never reconciled by a logical cancel)
        ex = d.get('execution_state', d.get('execution')); pub = d.get('publication_state', d.get('publication'))
        if ex not in EXEC_OPEN | {'closed'}: unverified.append(f'units:{alias}:{uid}'); continue
        if pub not in PUB_STATES or pub == 'publication_unknown': unverified.append(f'units:{alias}:{uid}:publication-unknown'); continue
        if pub in PUB_OPEN or ex in IN_FLIGHT: pending.append(f'PENDING:{alias}:accepted-unfinished:{uid}'); continue
        if d.get('cancelled') is True or d.get('superseded') is True or ex == 'closed': continue   # settled: no effect in flight, publication not_started/committed
        pending.append(f'PENDING:{alias}:accepted-unfinished:{uid}')
    for name in ('checkpoint.json', f'{alias}_checkpoint.json'):
        cp = B / 'checkpoints' / alias / name
        try: d = json.loads(cp.read_text())
        except FileNotFoundError: continue
        except Exception: unverified.append(f'checkpoint:{alias}'); continue
        if not isinstance(d, dict): unverified.append(f'checkpoint:{alias}'); continue
        if d.get('accepted_work'): pending.append(f'PENDING:{alias}:accepted-unfinished:checkpoint.accepted_work')
        if d.get('units_running'): pending.append(f'PENDING:{alias}:running:checkpoint.units_running')
        pr = d.get('pending_request')
        if pr:
            rid = pr if isinstance(pr, str) else (pr.get('id') if isinstance(pr, dict) else None)
            if isinstance(rid, str) and rid: owed(other, rid, th_other)
            else: unverified.append(f'checkpoint:{alias}:pending_request')
if peer_quiet and me_quiet:
    th_peer_at_me = thread_index(PEER, ME)
    pending += [f'PENDING:{PEER}:unread:{m["id"]}' for m in old_mine] + [f'PENDING:{ME}:unhandled:{m["id"]}' for m in old_theirs]
    if hc['wait']: owed(ME, hc['wait'], threads)
    if hm['wait']: owed(PEER, hm['wait'], th_peer_at_me)
    journals(PEER, ME, threads); journals(ME, PEER, th_peer_at_me)
    for a, h_ in ((PEER, hc), (ME, hm)):
        if h_['state'] == 'blocked': pending.append(f"PENDING:{a}:blocked:{re.sub(r'[^A-Za-z0-9:._-]', '_', h_['raw'])[:80]}")
    if hm['state'] == 'held': pending.append(f"PENDING:{ME}:hold:{re.sub(r'[^A-Za-z0-9:._-]', '_', hm['raw'])[:80]}")
    pending += [f'PENDING:{a}:lock:{k}' for k, (a, _) in sorted(locks.items()) if a in (PEER, ME)]
    if lean_me > 0: pending.append(f'PENDING:{ME}:running:lean={lean_me}')
    pending = list(dict.fromkeys(pending))
    fresh = [m for m in mine_at_peer if actionable_mine(m, False) and m not in old_mine] + [m for m in theirs_at_me if actionable_theirs(m, False) and m not in old_theirs]
    if fresh: unverified.append(f'in-flight:{len(fresh)}')
    if hb_error: unverified.append(f'heartbeat:{PEER}')
    if hm['record'] is not None: unverified.append(f'heartbeat:{ME}')
    unverified += OBS
    if recent_writes == -1: unverified.append('writes')
    if lean == -1 or lean_me == -1: unverified.append('attr')
    if peer_handled is None or my_handled is None: unverified.append('handled')
    if not locks_ok: unverified.append('locks')
    if pending: verdicts.insert(0, f'STALL-DUAL-QUIET(pending={len(pending)})')
    elif unverified: verdicts.insert(0, f"OK-IDLE-UNVERIFIED({','.join(dict.fromkeys(unverified))})")
    else: verdicts.insert(0, f'OK-INTENTIONAL-IDLE(inboxes-drained,no-owed-reply,no-open-unit,no-locks,no-attributed-work,writes{int(WRITE_MIN)}m=0)')
verdicts += defects
unknown.extend(o for o in OBS if o.startswith(('sender:', 'msg-read:')) and o not in unknown)   # rev 22 (R1): an unknown or unreadable sender record found after the OBS merge (thread_index(PEER, ME), inbox/ME/done) is still reported, also under STALL
for u in unknown: verdicts.append('UNKNOWN-' + u)
code = ' '.join(verdicts) if verdicts else 'OK'
age = lambda x: 'n/a' if x is None else f'{x:.0f}m'
attr = ('attr:ps-failed' if lean_seen is None else
        'attr:bound-tree+no-editor;' + ','.join(f'{k}={v}' for k, v in attr_counts.items()) + (f';{attr_reason}' if attr_reason else ''))
facts = (f"peer={hc['raw']} age={age(hc['age_min'])} writes{int(WRITE_MIN)}m={recent_writes} lean={lean}/{'?' if lean_seen is None else lean_seen} {attr} | "
         f"me={hm['raw']} age={age(hm['age_min'])} | "
         f"mine-unread@peer={len(mine_at_peer)}(actionable {len(old_mine)}) | my-unhandled={len(theirs_at_me)}(actionable {len(old_theirs)}) | "
         f"class peer:{hc['state']} me:{hm['state']}")
print(f"VERDICT {code} | {facts}")
for p in pending: print(p)
