# Replacing a running vat's binary (not a change to a living image)

What this directory is: the vat's process is stopped and a different binary, compiled ahead of time and
containing both the old and the new code, is started on the same journal. That is a process restart with
pre-linked code, not a change made inside a running image. The change made inside a running process (new
source compiled there by the REPL's `Eval`, no restart) is `../living/eval`. What is proved here (the two
binaries agree on the old journal, the pending reply recovered from the journal, the teeth) is about these
replacement binaries only.

Two residents of the living display have their code replaced while everything else keeps running: the
counter (vat 3) and the keeper (vat 7). The counter does not act on a press at once: it asks the keeper and
waits, holding the pending request and what it will do with the answer (`KAdd` or `KReset`) in its state.

| | old code | new code |
|---|---|---|
| keeper | answers every request `Yes` | answers an addition `By 2`: a change of behaviour |
| counter | replies `No1 \| Yes1` | replies `No \| Yes \| By n`: a new constructor; the state gains a field |

The replacement: the vat's process is stopped (`kill -9` is fine: the journal record is written before a
turn's effects, so the end of the journal is always a turn boundary), a new binary is started on the same
journal and spool, and the outside world sends it an upgrade record (kind 20). The new binary carries the
old turn function: it reads the journal with the old code, and from the upgrade record on it runs the new
code from the migrated state. The compositor, the other vats and the messages in flight are untouched: the
surface, its wiring and every pending message survive because nothing that holds them was stopped.

What this is not: the new code is compiled ahead of time, into a new binary that also contains the old
code. Code arriving inside a running process, compiled there by `Eval`, is O25. The process is replaced;
the image (the journal) continues.

## Run it

```sh
./build.sh                       # links bin/{counter1,counterU,counterL,keeper1,keeperU} and bin/board_tool
./live.sh fresh R; ./live.sh play R   # by hand: + and r press the buttons, k / c replace the keeper's /
                                      # counter's code, L the counter's lax twin, x kill -9 and restart, q quit
./demo.sh                        # the scenario below, without a person
DEMO_REMOTE=host ./demo.sh       # the resume after kill -9 runs on another machine
```

The binaries are `bin/*` linked from the checked-in `*.x64.S` / `*.arm8.S`, which are the bytes of the
in-logic compile theorems in `../hol/upgradec`. The transport is the multi-vat link of `machine/` (Rust; `board_ffi.c` when this was recorded).

Until the living display's terminal front end runs these vats, `live.sh` writes the compositor's messages
to the counter (attach, press) itself and prints the counter's surface from its update messages.

Recorded 2026-11-30, `DEMO_REMOTE=<host> ./demo.sh`, first machine an arm64 laptop, the resume on an x86_64
server (output cut to the counter's surface):

```
== old counter (vat 3) and old keeper (vat 7); two presses on [ +1 ]
counter shows: [ +1 ] [ reset ]  n = 2
== replace the keeper's code while everything runs: it now answers an addition with By 2
counter shows: [ +1 ] [ reset ]  n = 2
== a press on [ +1 ]: the keeper answers By 2, a case the old counter does not have; it keeps waiting
counter shows: [ +1 ] [ reset ]  n = 2  asking keeper
== replace the counter's code: the new code finds the By 2 in the journal and gives it to the pending request
counter shows: [ +1 ] [ reset ]  n = 4  by 2
== keep clicking: the counter counts by twos
counter shows: [ +1 ] [ reset ]  n = 8  by 2
== kill -9 the counter, start the same binary on its journal (another machine if DEMO_REMOTE is set)
Linux x86_64
counter shows: [ +1 ] [ reset ]  n = 8  by 2
counter shows: [ +1 ] [ reset ]  n = 10  by 2
== tooth 1: the same steps with the lax twin of the new counter, which does not keep what the old code could not read
counter shows: [ +1 ] [ reset ]  n = 2  asking keeper
counter shows: [ +1 ] [ reset ]  n = 2  asking keeper
== tooth 2: the keeper's upgrade record reaches the OLD keeper (it ignores it), which then answers a request with Yes
counter shows: [ +1 ] [ reset ]  n = 1
==   ... then the new keeper binary replays that journal: it switches at the record, answers the same request By 2,
==       and the transport refuses the different message at the same spool index
vat 7: replay diverged: message (7,0) in the spool is not what this journal produces
```

The spool's deduplication is what makes the replacement checkable: the new binary re-emits every message of
the replayed turns at the same spool index, and the transport stops it (exit 6) if one differs from what the
old process wrote. `counter_binaries_agree` below says this never happens for a journal the old binary wrote
without an upgrade record; tooth 2 is the case where that hypothesis fails.

## What is proved

Built on a build box against HOL4 `a9846ebe` / CakeML `ed31510b`, no `cheat`.

`../hol/upgrade/upgradeScript.sml`: the construction. `vturn t1 t2 mig isup keep` is the turn of the new
binary: old code until the upgrade record, then new code from `mig s`; records the old code cannot read and
the new code wants (`keep`) are collected while the old code runs and handed to the new code at the upgrade.
Lemmas, routine on their own: `vturn_run`, `vturn_kept` (the run is the run of the schedule in which every
kept record arrives just after the upgrade, a schedule the message system allows), `position_free_iff` (the
upgrade's position cannot be observed exactly when the new code simulates the old through the migration at
every state the old code reaches), `coloured_vturn_old`, `coloured_vturn_run` (the same on 64-byte records
with the cut colour).

`../hol/upgrade/residentsScript.sml`: the counter and the keeper.

- `counter_obligation`: at a pending request, the new code on the migrated state agrees with the old code
  on a reply exactly when the reply is not the new constructor:
  `s.note < 3 ∧ s.wait = SOME (q,k) ⇒ (c2 (cmig s) (7,22,q::tag::a::rest) = (cmig (FST (c1 s (7,22,q::tag::a::rest))), SND (c1 s (7,22,q::tag::a::rest))) ⇔ tag ≠ 2)`;
  `counter_new_case` says what the pending frame is given for `By a`: `ans2 k (By a)`, one case per frame.
- `counter_conservative`, `counter_position_free`: the counter's upgrade is a simulation through the
  migration (which adds a field), so where its upgrade record sits cannot be seen on journals without `By`.
- `counter_reply_early`: a `By a` reply that reached the old counter while it waited is given to the
  pending frame at the upgrade; the lax twin's state is the migrated state, still waiting on `q`.
- `keeper_not_conservative`, `keeper_position_matters`, `keeper_unrecorded`: the keeper's upgrade changes
  answers, so the record's position is observable and its new code alone does not replay its old journal.

`../hol/upgradeProg/upgradeRunScript.sml`: the same about the programs that are compiled and run.
`counter1_prog`, `counterU_prog`, `counterL_prog`, `keeper1_prog`, `keeperU_prog` are `host_prog` of the
translated turns (`*ProgScript.sml`); the old program's declarations are a prefix of the new one's.

- `counter_binaries_agree`: on every journal `J` of well-formed records with no upgrade record, vatNode's
  machine on `counterU_prog` emits exactly what it emits on `counter1_prog`
  (`run_outs counteru_str counteru_init J = run_outs counter1_str counter1_init J`, every output of either
  is a prefix of it and it is reached), and the two continue as hosts of corresponding states
  (`run_state counteru_str counteru_init J = (FST S1, Old (SND S1) (FILTER ckeep (MAP (rmsg o rnums) J)))`).
  `keeper_binaries_agree` likewise.
- `counter_upgrade_run`: on `J1 ++ u :: J2` with `u` the upgrade, the machine on `counterU_prog` emits the
  old binary's output on `J1` followed by the new code's, and continues as the host of
  `New (FST (feed c2 (cmig (FST (feed c1 cinit (MAP (rmsg o rnums) J1)))) (FILTER ckeep (MAP (rmsg o rnums) J1) ++ MAP (rmsg o rnums) J2)))`.
- `counter_lax_differs`: on the journal attach, press, `By 2`, upgrade, the upgraded counter is at
  `(n, wait, note) = (2, NONE, 3)` and the lax twin at `(0, SOME (0,KAdd), 1)`, and the machines on the
  two programs emit different outputs.
- `keeper_record_matters`, `keeper_old_consumed_upgrade`: the keeper's binary answers the same request
  differently according to where the upgrade record is, and if the record reached the old binary the new
  binary's replay differs from what the old one emitted.

`../hol/upgradec`: each of the five programs passes the type inferencer in the logic (`*_prog_safe`:
`safe_itree P (itree_semantics *_prog)`: no type error on any journal, including one another binary wrote)
and is compiled in the logic for x64 and arm8 (the `.S` files here). `counterU_arm8_x64_resume`,
`keeperU_arm8_x64_resume` (`upgradeResume`): the upgraded binary stopped on arm8 after any run and started
on x64 on the journal either runs out of memory or pauses in a state whose behaviour prunes the source
residual the arm8 run reached. Not proved here: that this residual is the one `counter_upgrade_run` names
(the link from the node's replies to the sequential machine is vatNode's crash refinement, not restated).

## What was false as first stated

- "The new code must replay the old logs" (the first run's `upgrade_then_cut`). For the counter it does
  (`counter_position_free`); for the keeper it does not (`keeper_unrecorded`), which is why the upgrade is a
  journal record and the new binary carries the old code. `position_free_iff` says exactly when it holds.
- "Pending continuations owe code only for the new cases" is not enough when a reply with a new case can
  arrive before the waiting vat is upgraded (the replier was upgraded first). The old code consumes it and
  cannot read it; without `keep` it is lost (`counter_reply_early`, tooth 1). The journal holds it, so the
  new binary can recover it: an advantage of an image that is a journal over an image that is a heap.
- "The upgrade record can be sent whenever": if it reaches the old binary, the journal says the switch
  happened where it did not (tooth 2, `keeper_old_consumed_upgrade`). The order is stop, start, then send.

## Open

- Code arriving inside a running process (O25): the CakeML REPL (`../vat-eval`) compiles at run time, but
  no theorem names its bytes (O31) and no vat installs a resident through it.
- The counter and keeper run with `live.sh` standing in for the compositor; on the living display's front
  end, vat 3 is drawn on surface 2.
- The colour rule here (`coloured`) and the living display's are the same rule written twice.
- The vats are general (`vturn` over any turn), the obligation theorem is for this counter; stated for
  every resident built with `vturn` whose reply type extends the old one it is not done.
