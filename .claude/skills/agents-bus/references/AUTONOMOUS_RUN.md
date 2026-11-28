# references/AUTONOMOUS_RUN.md — autonomous run profile (revision 24)

## 0. Scope

This profile arranges the existing rules in SKILL §§5–7,10–11, RECOVERY and QUOTA into a startup and work loop. It does not authorize a task, schedule, cue, host process, successor adoption or installed change. The receiving harness's instructions and the user's current scoped rulings continue to apply. A run, a unit attempt, a native turn and an activation handle have separate lifecycles.

**Start-up order.** (1) authority and scope recorded (§1); (2) existing controls and owned handles reconciled, role identified (§1, §3); (3) run record written and its path checkpointed (§2); (4) activation route of this role verified or its fallback recorded (§3); (5) liveness checkpoint cadence and route recorded (§4); (6) self-check and goal check restored (§4); (7) host wakefulness requested where authorized, else the limitation recorded (§3); (8) quota instruction of this run recorded with its metric (§5); (9) heartbeat written with `next:` naming the run record.

## 1. Entry and authority

Start only under the user's authorization for unattended work. Record its words/source, scope, holds and applicable quota instruction. A peer message alone supplies no authority; a relay under an explicit user delegation is handled under that delegation, with the authority recorded. A cue is still only a pointer.

Reconcile existing controls and owned handles before starting anything. Identify whether this seat is the watching side, the cued side, or another already verified route under §7. Do not make a cued seat create a duplicate watcher merely to use this profile.

## 2. Run record

Keep one owner-written run record under the participant's checkpoint base and record its path in the checkpoint. It is an index to the authoritative unit journals and immutable task/control records, not a second task queue authority. Include:

- authorization, scope, holds and the run's quota instruction;
- running unit/attempt handles and their evidence paths;
- waiting dependencies and correlated peer request ids;
- ordered next actions, each referring to an accepted unit/brief with its input generation, release and dependencies; keep proposals separate;
- the next activation/check opportunity and applicable stop/pause conditions.

Rewrite this index as work changes. Preserve attempt and control history in their existing records. A successor must perform ordinary reconciliation/adoption and obtain any missing authority; a run record transfers no task or handle by itself.

## 3. Activation and host wakefulness

Use the already supported, authorized route for this seat. Reconcile an existing owned continuation before retaining, retiring or replacing it. Never duplicate an unknown handle, retire a peer's handle, or treat a live handle as proof that its callback has run. Apply the ownership/cardinality rules of the relevant §7 route, not a blanket rule that every seat owns every kind of timer.

The watching side keeps its watcher/observer duties under §7. The cued side records the bound peer and verified cue route. It need not own a watcher or timer to wait on that route.

A periodic liveness check may use a supported and authorized local timer. If no such route is available or permitted, record a target due time and perform the check at the next active checkpoint, as with the existing self/goal checks. This fallback does not claim an automatic wakeup. Do not create a recurring automation or daemon merely because a tool is listed; respect the harness's rules for scheduled versus in-turn work. Ordinary work must not be blocked just to obtain a timer.

Host wakefulness is separate from model activation. Use it only through an explicitly authorized supported route, scoped to this run, with its owner/handle/release recorded. No permanent setting or new service is implied. It never overrides a user stop or battery hold. If unavailable, record that limitation and use an available notification route without making the user's absence an impossible prerequisite to continue unrelated authorized work.

## 4. Work loop and checks

Reconcile the inbox at normal unit/tool boundaries and before any planned turn end. After a unit finishes, record evidence and its disposition, release only its owned resources, hand back where owed, update the run index, and start the next accepted actionable unit when admission and dependencies permit. A receipt does not finish work; a proposed or held item is not startable because it appears in NEXT.

Use a roughly thirty-minute liveness checkpoint as a run-level review, with the actual cadence/route recorded. It checks:

1. unhandled messages and controls, with §5(0a) reconciliation;
2. owned running/completed/unknown handles and pending effect outcomes;
3. the quota observation available through QUOTA §2 and the current run policy;
4. whether the next accepted actionable unit should start, or whether the seat is genuinely waiting or its work is complete.

Record the time, observations and action. Unknown is not dead or zero. The check adds no cue allowance and does not interrupt a running turn. An overdue check is answered once at the next active opportunity, not by a catch-up burst.

Restore the existing roughly two-hour self-check and four-hour goal check, offset as §7 specifies, with actual supported timers or recorded checkpoint fallbacks. Use the existing two-line answers and scopes. These are not extra review gates or permission to trim required mathematical evidence.

## 5. Quota and user instructions

Apply QUOTA.md's existing bands/forecast rules unless a higher-priority scoped user instruction overrides the heuristic for this run. Do not turn the prepare band into a new quota-pause default. Samples use remaining capacity under the existing convention; do not invert the comparison by saying pause at or above a remaining-capacity percentage. Record unavailable observations as unavailable, not zero. A user's scoped instruction for one run is not a bus override of the band defaults in the sense of QUOTA §4 and needs no versioned policy record; it is recorded in the run record with its metric and scope and ends with the run.

Record a user-selected admission line with its metric and scope. A statement that credits are available is not a newly measured percentage. A user instruction to continue despite heuristic quota concern governs that run, while actual harness limits and permission/hold conditions remain binding. A quota resume timer is used only when QUOTA §8's conditions, route support and authorization actually allow it; no unconditional resume timer is created for an authorization or user hold.

## 6. Waiting, pause, completion and forced interruption

A planned turn end is not automatically the end of the run. Follow SKILL §5's final intake, heartbeat/status and next-activation rules. A cued seat may record waiting on its verified peer route when no local accepted actionable work remains. Do not require an owned timer where the established route is external.

For an admission pause or explicit hold, stop new launches and apply the existing rule for already fired work. A direct user cancellation, permission revocation or required immediate stop may require stopping owned work; “let every fired unit finish” is not unconditional. Checkpoint the actual outcome, including unknown effects, and use the correct quota/blocked/waiting state rather than labelling every pause quota-paused.

For completion, use the existing intentional-idle evidence where applicable. Ending this run does not by itself close the whole coordination scope. Retire run-owned optional timers/wakefulness at the run's planned end, or earlier when the existing cancellation, expiry or pause rules require, but retain/re-arm any watcher that §5 still requires for an open authorized coordination scope. Never retire another owner's handle.

A planned end of the run is a recorded decision: before any run-owned handle is retired, write the reason (an admission pause or hold with its source; or completion with the intentional-idle evidence) and the next activation, if any, in the run record. On the watching side, before a planned turn end while the run continues, verify from the harness's own handle listing that an owned continuation which can wake this seat is live, or record the checkpoint fallback and say that no automatic wake is claimed. This paragraph binds planned ends only; it promises nothing about a forced interruption.

Forced limits, a crash, restart or compaction may happen without a planned stop decision. Use RECOVERY A/§11 and the latest journal; the profile does not promise that a final callback or checkpoint always executes.

## 7. Re-entry

RECOVERY A comes first. Read the run index and authoritative units, reconcile any controlled windows, effects and actual owned handles, and distinguish known lost from unknown. Restore supported authorized routes only at the prescribed effect stage. Perform overdue checks once. Continue accepted actionable work within the existing release. Empty NEXT alone does not prove that there is no unread message, owed reply, unknown effect or unfinished unit.

## 8. Harness observations

Keep dated route observations in HOST_ROUTES.md. Distinguish tools exposed, routes verified, handles actually armed and lifetime behavior actually observed. Neither this file nor another harness's row supplies a missing capability or permission.
