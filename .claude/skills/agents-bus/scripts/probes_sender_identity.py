#!/usr/bin/env python3
"""BUS-04 regression probes: exact sender identity in deadlock_check.py (rev 22 candidate).
Usage: python3 -I probes_sender_identity.py [<helper path>]   (default: the deadlock_check.py beside this file)
Mock buses in a temp dir; an empty `ps` stub first on PATH (no compiler process: attribution lean=0, deterministic); both heartbeats idle,
both handled records valid, an existing empty --writes-dir, no locks: every fixture reaches the rev-21 dual-quiet evaluation, so a drained
inbox reads OK-INTENTIONAL-IDLE and anything else is visible. Seats: claude, claude-paper4, codex, codex-paper, paper4 (suffix case).
Groups (BRIEF.md step 2): (a) prefix/suffix aliases in BOTH inbox directions; (b) done/ supersession and the reply/pending consumers;
(c) the matching sender stays included; (d) subject/slug/body text naming another alias confers no identity; (e) missing / malformed /
inconsistent / unreadable header -> UNKNOWN, not a drained inbox (e15-e18: late archived records in inbox/ME/done, R1); (f) thread-precedence controls (must be green on the OLD helper too).
Exit 0 iff every probe passes; the last line names the failing groups."""
import json, os, subprocess, sys, tempfile, time, pathlib, shutil
H = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else pathlib.Path(__file__).with_name('deadlock_check.py')
tmp = pathlib.Path(tempfile.mkdtemp(prefix='bus04_'))
SEATS = ('claude', 'claude-paper4', 'codex', 'codex-paper', 'paper4')
def utc(d): return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(time.time() + d))
def fx(name, me, peer, msgs=(), peer_hb='idle', handled=None):
    """msgs: (box, id, header text, age_min); box 'X' or 'X/done'. handled: {alias: [ids]}."""
    r = tmp / name
    for a in SEATS:
        for q in (f'inbox/{a}/done', f'checkpoints/{a}/units'): (r / q).mkdir(parents=True, exist_ok=True)
    for q in ('heartbeat', 'bin', 'work'): (r / q).mkdir(parents=True, exist_ok=True)
    (r / f'heartbeat/{peer}').write_text(f'{utc(-60)} {peer}-instance {peer_hb}\n'); (r / f'heartbeat/{me}').write_text(f'{utc(-60)} {me}-instance idle\n')
    for a in (me, peer): (r / f'checkpoints/{a}/handled.json').write_text(json.dumps((handled or {}).get(a, [])))
    ps = r / 'bin/ps'; ps.write_text('#!/bin/sh\nexit 0\n'); ps.chmod(0o755)
    for box, mid, hdr, age in msgs:
        p = r / 'inbox' / box / f'{mid}.md'; p.write_text(hdr + '\n\nbody\n'); t = time.time() - age * 60; os.utime(p, (t, t))
    return r
def run(r, me, peer):
    p = subprocess.run([sys.executable, '-I', str(H), '--bus', str(r), '--me', me, '--peer', peer, '--writes-dir', str(r / 'work')],
                       capture_output=True, text=True, env=dict(os.environ, PATH=f"{r / 'bin'}:{os.environ.get('PATH', '')}", PYTHONDONTWRITEBYTECODE='1'))
    return (p.stdout.strip() or p.stderr.strip())
def hdr(frm, to, typ='request', **kw):
    return '\n'.join([f'from: {frm}', f'to: {to}', f'type: {typ}'] + [f'{k.replace("_", "-")}: {v}' for k, v in kw.items()])
INTENT = 'VERDICT OK-INTENTIONAL-IDLE('
def pend(o): return [l for l in o.splitlines() if l.startswith('PENDING:')]
res = []
def probe(group, name, o, ok): res.append((group, name, bool(ok), o))
P4 = '20261023T100000Z-claude-paper4-ask-0000aaaa'      # a claude-paper4 message whose id contains `-claude-`
CL = '20261023T100100Z-claude-ask-0000bbbb'             # a claude message
# ---------------- (a) prefix / suffix aliases, both directions ----------------
r = fx('a1_mine_at_peer', 'claude', 'codex', [('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'claude', 'codex')
probe('a', 'a1 me=claude: a claude-paper4 message unread in inbox/codex is NOT mine -> intentional idle, mine-unread@peer=0, no D2',
      o, o.startswith(INTENT) and 'mine-unread@peer=0' in o and 'D2-' not in o and not pend(o))
r = fx('a2_theirs_at_me', 'codex', 'claude', [('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'codex', 'claude')
probe('a', 'a2 me=codex peer=claude: a claude-paper4 message in my inbox is NOT the peer\'s -> intentional idle, my-unhandled=0, no D5',
      o, o.startswith(INTENT) and 'my-unhandled=0' in o and 'D5-' not in o and not pend(o))
r = fx('a3_suffix', 'paper4', 'codex', [('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'paper4', 'codex')
probe('a', 'a3 suffix alias me=paper4: `-paper4-` inside a claude-paper4 id confers nothing -> intentional idle',
      o, o.startswith(INTENT) and 'mine-unread@peer=0' in o and not pend(o))
r = fx('a4_codex_prefix', 'claude', 'codex', [('claude', '20261023T100200Z-codex-paper-ask-0000cccc', hdr('codex-paper', 'claude'), 10)]); o = run(r, 'claude', 'codex')
probe('a', 'a4 peer=codex: a codex-paper message in my inbox is NOT the peer\'s -> intentional idle, no D5',
      o, o.startswith(INTENT) and 'my-unhandled=0' in o and 'D5-' not in o)
# ---------------- (b) done/ supersession and the reply / pending consumers ----------------
REQ = '20261023T090000Z-codex-ask-0000dddd'
r = fx('b1_done_foreign_successor', 'claude', 'codex', [('codex', '20261023T100300Z-claude-r1-0000eeee', hdr('claude', 'codex', 'reply', re=REQ, state='done'), 10),
                                                           ('codex/done', '20261023T100400Z-claude-paper4-r2-0000ffff', hdr('claude-paper4', 'codex', 'reply', re=REQ, state='done'), 5)])
o = run(r, 'claude', 'codex')
probe('b', 'b1 a claude-paper4 successor in inbox/codex/done does NOT supersede my unread reply -> STALL pending=1 + D2',
      o, 'STALL-DUAL-QUIET(pending=1)' in o and pend(o) == ['PENDING:codex:unread:20261023T100300Z-claude-r1-0000eeee'] and 'D2-PEER-QUIET-UNREAD' in o)
r = fx('b2_d3a_foreign_reply', 'claude', 'codex', [('codex', '20261023T100500Z-claude-paper4-done-00001111', hdr('claude-paper4', 'codex', 'reply', re=REQ, state='done'), 5)],
       peer_hb=f'waiting:{REQ}', handled={'claude': [REQ]})
o = run(r, 'claude', 'codex')
probe('b', 'b2 peer waits on REQ; only claude-paper4 replied -> my reply is still owed (D3b, PENDING:claude:reply-owed), never D3a',
      o, 'D3a' not in o and 'D3b-REPLY-OWED-BY-ME' in o and f'PENDING:claude:reply-owed:{REQ}' in pend(o))
r = fx('b3_owed_done_foreign', 'claude', 'codex', [('codex/done', '20261023T100600Z-claude-paper4-done-00002222', hdr('claude-paper4', 'codex', 'reply', re=REQ, state='done'), 30)],
       peer_hb=f'waiting:{REQ}', handled={'claude': [REQ], 'codex': ['20261023T100600Z-claude-paper4-done-00002222']})
o = run(r, 'claude', 'codex')
probe('b', 'b3 a terminal claude-paper4 reply archived in done/ does not close the request the peer awaits from me -> PENDING:claude:reply-owed',
      o, f'PENDING:claude:reply-owed:{REQ}' in pend(o) and 'INTENTIONAL' not in o)
MYREQ = '20261023T090500Z-claude-ask-00003333'
cp = {'pending_request': MYREQ}
r = fx('b4_peer_owes_foreign', 'claude', 'codex', [('claude/done', '20261023T100700Z-codex-paper-done-00004444', hdr('codex-paper', 'claude', 'reply', re=MYREQ, state='done'), 30)],
       handled={'claude': ['20261023T100700Z-codex-paper-done-00004444']})
(r / 'checkpoints/claude/checkpoint.json').write_text(json.dumps(cp)); o = run(r, 'claude', 'codex')
probe('b', 'b4 my checkpoint awaits MYREQ; only codex-paper replied (done/) -> PENDING:codex:reply-owed (th_peer_at_me exact)',
      o, f'PENDING:codex:reply-owed:{MYREQ}' in pend(o) and 'INTENTIONAL' not in o)
# ---------------- (c) the matching sender stays included ----------------
r = fx('c1_mine', 'claude', 'codex', [('codex', CL, hdr('claude', 'codex'), 10), ('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'claude', 'codex')
probe('c', 'c1 me=claude: my own message stays actionable beside a claude-paper4 one -> STALL pending=1 (mine only) + D2',
      o, pend(o) == [f'PENDING:codex:unread:{CL}'] and 'mine-unread@peer=1(actionable 1)' in o and 'D2-PEER-QUIET-UNREAD' in o)
r = fx('c2_mine_p4', 'claude-paper4', 'codex', [('codex', CL, hdr('claude', 'codex'), 10), ('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'claude-paper4', 'codex')
probe('c', 'c2 me=claude-paper4: its own message included, the claude one excluded -> pending = [P4]',
      o, pend(o) == [f'PENDING:codex:unread:{P4}'] and 'mine-unread@peer=1(actionable 1)' in o)
r = fx('c3_theirs', 'codex', 'claude', [('codex', CL, hdr('claude', 'codex'), 10), ('codex', P4, hdr('claude-paper4', 'codex'), 10)]); o = run(r, 'codex', 'claude')
probe('c', 'c3 me=codex peer=claude: the claude message is the peer\'s (D5, PENDING:codex:unhandled:CL), the claude-paper4 one is not',
      o, pend(o) == [f'PENDING:codex:unhandled:{CL}'] and 'D5-I-OWE' in o and 'my-unhandled=1(actionable 1)' in o)
r = fx('c4_done_own_successor', 'claude', 'codex', [('codex', '20261023T100300Z-claude-r1-0000eeee', hdr('claude', 'codex', 'reply', re=REQ, state='done'), 10),
                                                       ('codex/done', '20261023T100400Z-claude-r2-0000ffff', hdr('claude', 'codex', 'reply', re=REQ, state='done'), 5)])
o = run(r, 'claude', 'codex')
probe('c', 'c4 my own successor in done/ still supersedes my older reply -> intentional idle', o, o.startswith(INTENT))
# ---------------- (d) subject / slug / body text confers no identity ----------------
r = fx('d1_slug', 'claude', 'codex', [('claude', '20261023T100800Z-claude-paper4-ask-codex-review-00005555', hdr('claude-paper4', 'claude', subject='from codex: review'), 10)])
o = run(r, 'claude', 'codex')
probe('d', 'd1 peer=codex: a claude-paper4 message whose slug/subject names codex is NOT the peer\'s -> intentional idle',
      o, o.startswith(INTENT) and 'my-unhandled=0' in o)
r = fx('d2_body', 'codex', 'claude', [('codex', '20261023T100900Z-claude-paper4-note-claude-00006666', hdr('claude-paper4', 'codex', subject='claude'), 10)])
(r / 'inbox/codex/20261023T100900Z-claude-paper4-note-claude-00006666.md').write_text(hdr('claude-paper4', 'codex', subject='claude') + '\n\nfrom: claude\nre: x\n')
t = time.time() - 600; os.utime(r / 'inbox/codex/20261023T100900Z-claude-paper4-note-claude-00006666.md', (t, t)); o = run(r, 'codex', 'claude')
probe('d', 'd2 peer=claude: slug `-claude-`, subject `claude` and a BODY line `from: claude` confer nothing -> intentional idle',
      o, o.startswith(INTENT) and 'my-unhandled=0' in o)
# ---------------- (e) missing / malformed / inconsistent / unreadable -> UNKNOWN ----------------
def unknown_case(group, name, mid, header, me, peer, box, token): return fx(group + '_' + name, me, peer, [(box, mid, header, 10)])
for nm, mid, header, me, peer, box, token in [
    ('e1_missing', CL, 'to: codex\ntype: request', 'claude', 'codex', 'codex', 'sender:codex:from-missing'),
    ('e2_dup', CL, 'from: claude\nfrom: codex\nto: codex\ntype: request', 'claude', 'codex', 'codex', 'sender:codex:from-malformed'),
    ('e3_space', CL, 'from: claude paper4\nto: codex\ntype: request', 'claude', 'codex', 'codex', 'sender:codex:from-malformed'),
    ('e4_inconsistent_me', CL, hdr('claude-paper4', 'codex'), 'claude', 'codex', 'codex', 'sender:codex:from-inconsistent'),
    ('e5_inconsistent_hdr', CL, hdr('claude-paper4', 'codex'), 'claude-paper4', 'codex', 'codex', 'sender:codex:from-inconsistent'),
    ('e6_missing_ambiguous_id', P4, 'to: codex\ntype: request', 'claude', 'codex', 'codex', 'sender:codex:from-missing'),
    ('e7_theirs_missing', CL, 'to: codex\ntype: request', 'codex', 'claude', 'codex', 'sender:codex:from-missing'),
    ('e8_done_missing', '20261023T101000Z-claude-r2-00007777', 're: ' + REQ + '\nstate: done\ntype: reply', 'claude', 'codex', 'codex/done', 'sender:codex/done:from-missing'),
    ('e9_name_not_id', 'note-from-claude', 'to: codex\ntype: request', 'claude', 'codex', 'codex', 'sender:codex:from-missing')]:
    r = unknown_case('e', nm, mid, header, me, peer, box, token); o = run(r, me, peer)
    probe('e', f'{nm} -> OK-IDLE-UNVERIFIED({token}) + UNKNOWN-{token}; never intentional, never counted (no D2/D5, no PENDING)',
          o, f'VERDICT OK-IDLE-UNVERIFIED(' in o and token in o.split('|')[0].split('OK-IDLE-UNVERIFIED(')[1] and f'UNKNOWN-{token}' in o
          and 'INTENTIONAL' not in o and 'D2-' not in o and 'D5-' not in o and not pend(o))
# e10 unreadable file (permission 0) whose id names me
r = fx('e10_unreadable', 'claude', 'codex', [('codex', CL, hdr('claude', 'codex'), 10)]); f = r / f'inbox/codex/{CL}.md'; f.chmod(0)
try: o = run(r, 'claude', 'codex')
finally: f.chmod(0o644)
probe('e', 'e10 unreadable file with my id -> OK-IDLE-UNVERIFIED(msg-read:codex) + UNKNOWN-msg-read:codex; never counted with empty headers',
      o, 'VERDICT OK-IDLE-UNVERIFIED(' in o and 'UNKNOWN-msg-read:codex' in o and 'D2-' not in o and not pend(o))
# controls: the fallback is exact — a header problem on a record that cannot be the alias's leaves the verdict intentional
for nm, mid, header in [('e11_missing_other_id', '20261023T101100Z-paper4-ask-00008888', 'to: claude\ntype: request'),
                        ('e12_inconsistent_other', '20261023T101200Z-paper4-ask-00009999', hdr('codex-paper', 'claude'))]:
    r = fx('e_' + nm, 'claude', 'codex', [('claude', mid, header, 10)]); o = run(r, 'claude', 'codex')
    probe('e', f'{nm} control (me=claude peer=codex, inbox/claude): id `paper4-…` cannot be codex\'s and the header does not name codex -> intentional idle, no UNKNOWN-sender',
          o, o.startswith(INTENT) and 'UNKNOWN-sender' not in o)
# e14: the fallback is not a prefix test in the other direction either — a headerless `codex-paper-…` id MAY be codex's (slug `paper-…`): UNKNOWN
r = fx('e14_missing_codex_paper_id', 'claude', 'codex', [('claude', '20261023T101400Z-codex-paper-ask-0000acac', 'to: claude\ntype: request', 10)]); o = run(r, 'claude', 'codex')
probe('e', 'e14 headerless id `codex-paper-ask-…` in my inbox, peer=codex: ambiguous id -> OK-IDLE-UNVERIFIED(sender:claude:from-missing), no D5',
      o, 'VERDICT OK-IDLE-UNVERIFIED(' in o and 'UNKNOWN-sender:claude:from-missing' in o and 'D5-' not in o and not pend(o))
# e13: unknown sender beside a known actionable item -> STALL still reported, the unknown also reported
r = fx('e13_unknown_plus_pending', 'claude', 'codex', [('codex', CL, hdr('claude', 'codex'), 10), ('codex', '20261023T101300Z-claude-x-0000abab', 'to: codex', 10)]); o = run(r, 'claude', 'codex')
probe('e', 'e13 one exact item + one unknown-sender item -> STALL pending=1 (the exact one) + D2 + UNKNOWN-sender:codex:from-missing',
      o, pend(o) == [f'PENDING:codex:unread:{CL}'] and 'D2-PEER-QUIET-UNREAD' in o and 'UNKNOWN-sender:codex:from-missing' in o)
# e15-e18 (Codex BUS-04 review R1): an archived record in inbox/ME/done that only the LATE thread_index(PEER, ME) reads (both quiet), after the early
# OBS merge. Unreadable (permission 0, or a dangling symlink) -> UNKNOWN-msg-read:done is emitted, also under STALL; a known pending count is kept
# unchanged and no pending owner is manufactured from the unknown record. e18 = the readable headerless counterpart (UNKNOWN-sender:claude/done).
LATE = '20261023T101500Z-codex-reply-0000adad'   # id names the peer (codex): possibly the peer's reply to me
def late_case(name, with_pending, how):
    msgs = [('codex', CL, hdr('claude', 'codex'), 10)] if with_pending else []
    r = fx('e_' + name, 'claude', 'codex', msgs); f = r / f'inbox/claude/done/{LATE}.md'
    if how == 'chmod': f.write_text(hdr('codex', 'claude', 'reply', re=MYREQ, state='done') + '\n\nbody\n'); f.chmod(0)
    elif how == 'symlink': f.symlink_to(r / 'no-such-target.md')
    else: f.write_text('to: claude\ntype: reply\nre: ' + MYREQ + '\nstate: done\n\nbody\n')
    try: return run(r, 'claude', 'codex')
    finally:
        if how == 'chmod': f.chmod(0o644)
o = late_case('e15_late_unreadable_no_pending', False, 'chmod')
probe('e', 'e15 late unreadable archived record in inbox/claude/done, nothing pending -> OK-IDLE-UNVERIFIED(msg-read:done) + UNKNOWN-msg-read:done, no PENDING',
      o, 'VERDICT OK-IDLE-UNVERIFIED(msg-read:done)' in o and 'UNKNOWN-msg-read:done' in o and 'INTENTIONAL' not in o and not pend(o))
o = late_case('e16_late_unreadable_with_pending', True, 'chmod')
probe('e', 'e16 late unreadable archived record + one known pending item -> STALL pending=1 (unchanged) + D2 + UNKNOWN-msg-read:done',
      o, 'STALL-DUAL-QUIET(pending=1)' in o and pend(o) == [f'PENDING:codex:unread:{CL}'] and 'D2-PEER-QUIET-UNREAD' in o and 'UNKNOWN-msg-read:done' in o)
o = late_case('e17_late_dangling_symlink_with_pending', True, 'symlink')
probe('e', 'e17 late dangling-symlink archived record + one known pending item -> STALL pending=1 (unchanged) + UNKNOWN-msg-read:done',
      o, 'STALL-DUAL-QUIET(pending=1)' in o and pend(o) == [f'PENDING:codex:unread:{CL}'] and 'UNKNOWN-msg-read:done' in o)
o = late_case('e18_late_headerless_with_pending', True, 'headerless')
probe('e', 'e18 late READABLE headerless archived record + one known pending item -> STALL pending=1 (unchanged) + UNKNOWN-sender:claude/done:from-missing',
      o, 'STALL-DUAL-QUIET(pending=1)' in o and pend(o) == [f'PENDING:codex:unread:{CL}'] and 'UNKNOWN-sender:claude/done:from-missing' in o)
# ---------------- (f) thread-precedence controls (identical on the old helper) ----------------
R1 = '20261023T100300Z-claude-r1-0000eeee'
def th(name, later, later_box='codex', peer_hb='idle', handled=None):
    msgs = [('codex', R1, hdr('claude', 'codex', 'reply', re=REQ, state='done'), 10)] + [(later_box, mid, h_, 5) for mid, h_ in later]
    r = fx('f_' + name, 'claude', 'codex', msgs, peer_hb=peer_hb, handled=handled); return run(r, 'claude', 'codex')
o = th('receipt_never_supersedes', [('20261023T100400Z-claude-rcpt-0000f001', hdr('claude', 'codex', 'reply', re=REQ, state='received'))])
probe('f', 'f1 a later bare receipt never supersedes my done reply -> R1 still pending', o, f'PENDING:codex:unread:{R1}' in pend(o))
o = th('lower_rank', [('20261023T100400Z-claude-acc-0000f002', hdr('claude', 'codex', 'reply', re=REQ, state='accepted'))])
probe('f', 'f2 a later accepted (rank 1) does not supersede done (rank 2) -> R1 pending', o, f'PENDING:codex:unread:{R1}' in pend(o))
o = th('equal_rank_inbox', [('20261023T100400Z-claude-r2-0000f003', hdr('claude', 'codex', 'reply', re=REQ, state='done'))])
probe('f', 'f3 a later done (equal rank) supersedes R1; the successor itself is pending', o, f'PENDING:codex:unread:{R1}' not in pend(o) and 'PENDING:codex:unread:20261023T100400Z-claude-r2-0000f003' in pend(o))
o = th('cancelled_done', [('20261023T100400Z-claude-cx-0000f004', hdr('claude', 'codex', 'reply', re=REQ, state='cancelled'))], later_box='codex/done')
probe('f', 'f4 a later cancelled (rank 3) archived in done/ supersedes R1 -> intentional idle', o, o.startswith(INTENT))
o = th('earlier_never', [('20261023T100000Z-claude-r0-0000f005', hdr('claude', 'codex', 'reply', re=REQ, state='cancelled'))], later_box='codex/done')
probe('f', 'f5 an EARLIER cancelled message never supersedes R1 -> R1 pending', o, f'PENDING:codex:unread:{R1}' in pend(o))
o = th('d3a_own', [], peer_hb=f'waiting:{REQ}', handled={'claude': [REQ]})
probe('f', 'f6 peer waits on REQ, my own done reply unread -> D3a-REPLY-AVAILABLE-UNREAD', o, 'D3a-REPLY-AVAILABLE-UNREAD' in o)
o = th('d3a_receipt_after', [('20261023T100400Z-claude-rcpt-0000f007', hdr('claude', 'codex', 'reply', re=REQ, state='received'))], peer_hb=f'waiting:{REQ}', handled={'claude': [REQ]})
probe('f', 'f7 a later receipt never replaces the substantive reply -> D3a stays', o, 'D3a-REPLY-AVAILABLE-UNREAD' in o)
o = th('handled_newest', [('20261023T100400Z-claude-r2-0000f008', hdr('claude', 'codex', 'reply', re=REQ, state='done'))], handled={'codex': ['20261023T100400Z-claude-r2-0000f008']})
probe('f', 'f8 superseded + handled newest -> intentional idle (B5a analogue)', o, o.startswith(INTENT))
shutil.rmtree(tmp, ignore_errors=True)
print(f'# helper {H}')
for g, n, ok, o in res: print(('PASS' if ok else 'FAIL'), f'({g})', n, '|', o.replace('\n', ' // ')[:260])
bad = sorted({g for g, _, ok, _ in res if not ok})
print(f"PASS {sum(ok for _, _, ok, _ in res)} FAIL {sum(not ok for _, _, ok, _ in res)} failing-groups={','.join(bad) or 'none'}")
sys.exit(0 if not bad else 1)
