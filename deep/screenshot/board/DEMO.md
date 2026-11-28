# A three-vat interface captured mid-flight and restored on another machine: what was run

Three OS processes (harbor, rail, panel) run the same binary, the CakeML program `board_prog`
(`../hol/board/boardProgScript.sml`): the journaling shim of `deep/hol/vat` unchanged, and an event loop whose
turn is straight-line code. A process learns whether it is a source or the panel from the first message it
consumes, so its role is in its journal. The processes talk only through files: each has a journal, and all
share a spool directory with one file per message. `board_ffi.c` (about 230 lines of C, trusted) moves the
bytes. Everything that decides anything, including whether a reading is admitted, is CakeML.

- `board.x64.S`, `board.arm8.S`: the verified compiler's output, produced inside HOL (see the end).
- `board_ffi.c`: journal, spool, the four FFI calls. `board_tool.c`: `inject`, `screen`, `pending`, `settle`,
  `journal`, `spool`; these look at files and write the user's messages, and are not part of a vat.
- `build.sh` links both for the machine it runs on. `board.sh` runs pieces of the scenario in one directory:
  it starts processes detached with a PID file, signals them only by that PID, injects, copies.
- `demo.sh` is the whole experiment below:
  `BOARD_A=<host> BOARD_A_DIR=<dir> BOARD_B=<host> BOARD_B_DIR=<dir> BOARD_SCRATCH=<local dir> ./demo.sh`.

## The protocol

A message is the bytes given to one `emit`; byte 0 is the destination vat. The k-th emit of vat v since its
process started is message (v,k), stored as `spool/<v>.<k>`. Vat ids: 1 harbor, 2 rail, 3 panel, 254 the screen
(nobody reads it; its messages are what is shown), 255 the user as a sender, 0 nobody. A vat consuming message
(u,i) reads the 64-byte record `1, u, i mod 256, i div 256, message bytes 1..60` (`rec_of` in
`../hol/sys/vatSysScript.sml`) and journals it before acting. A message is acknowledged only by being in the
receiver's journal. A restarted process replays its journal and so emits the same messages under the same
names; `emit` finds the files there and writes nothing. That is all the deduplication there is.

Every turn emits exactly two 61-byte messages; a turn with nothing to say addresses them to 0. Payloads:
`CONFIG(role,v0)`, `PUB(v)`, `SUB(epoch)`, `POKE(epoch)`, `DATA(epoch,rev,v)`, `CLICK(provider)`, `REFRESH`,
`PATCH(clicks,provider,value,rev,epoch)`. A click carries a route: the panel binds to that provider, raises
its epoch, resets its cursor and subscribes. `REFRESH` is one button whose message goes to whichever provider
is bound now. The panel admits `DATA` only from the bound provider, with the current epoch, with a revision
greater than its cursor.

## Run of 2026-11-28

A is an x86-64 Linux machine, B a second x86-64 Linux machine elsewhere, and the script ran on an arm64 Mac,
which also restored the capture with the binary from `board.arm8.S`. Output of `demo.sh`, unedited:

```

== build on A, on B and here, from the checked-in compiler output
built board (x64) and board_tool
Linux 6.11.0-29-generic x86_64
built board (x64) and board_tool
Linux 6.12.107+deb13-cloud-amd64 x86_64
built board (arm8) and board_tool
Darwin 27.2.0 arm64

== CONTROL on A: the whole scenario, never captured (rail is paused over the two clicks, then continued)
(user,0) -> harbor: CONFIG role=1 v0=10
(user,1) -> rail: CONFIG role=1 v0=20
(user,2) -> panel: CONFIG role=2 v0=0
(user,3) -> harbor: PUB value=11
(user,4) -> rail: PUB value=21
(user,5) -> panel: CLICK provider=harbor
(user,6) -> panel: REFRESH
(user,7) -> panel: CLICK provider=rail
(user,8) -> panel: CLICK provider=rail
(user,9) -> harbor: PUB value=12
(user,10) -> panel: REFRESH
(user,11) -> rail: PUB value=22
(user,12) -> panel: CLICK provider=harbor
(user,13) -> harbor: PUB value=13
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,11) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
(panel,19) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3
(panel,23) PATCH clicks=3 headline=rail value=21 rev=3 epoch=3
(panel,25) PATCH clicks=3 headline=rail value=22 rev=4 epoch=3
(panel,27) PATCH clicks=4 headline=nobody value=0 rev=0 epoch=4
(panel,29) PATCH clicks=4 headline=harbor value=12 rev=4 epoch=4
(panel,31) PATCH clicks=4 headline=harbor value=13 rev=5 epoch=4
shown: 4 clicks, headline from harbor: 13
j.1 99b0b3717703a2cd
j.2 9b3bf389167893c4
j.3 5258acd0aea91974

== A: start harbor, rail, panel; configure; publish; click harbor; refresh
(user,0) -> harbor: CONFIG role=1 v0=10
(user,1) -> rail: CONFIG role=1 v0=20
(user,2) -> panel: CONFIG role=2 v0=0
(user,3) -> harbor: PUB value=11
(user,4) -> rail: PUB value=21
(user,5) -> panel: CLICK provider=harbor
(user,6) -> panel: REFRESH
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
shown: 1 clicks, headline from harbor: 11

== A: mid-flight: rail stops running; click rail twice; harbor publishes for the route just replaced
(user,7) -> panel: CLICK provider=rail
(user,8) -> panel: CLICK provider=rail
(user,9) -> harbor: PUB value=12
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,11) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
shown: 3 clicks, headline from nobody: 0
-- in flight:
(panel,10) -> rail: SUB epoch=2
(panel,12) -> rail: SUB epoch=3
pending: 2
-- the panel's journal:
0: (user,2) CONFIG role=2 v0=0
1: (user,5) CLICK provider=harbor
2: (harbor,4) DATA epoch=1 rev=2 value=11
3: (user,6) REFRESH
4: (harbor,6) DATA epoch=1 rev=3 value=11
5: (user,7) CLICK provider=rail
6: (user,8) CLICK provider=rail
7: (harbor,8) DATA epoch=1 rev=4 value=12

== CAPTURE on A: stop the three processes, copy journals and spool, kill -9 the processes
capture: 43 files, 51200 bytes as a tar, sha256 f7c72a9fbc8ad229

== FROZEN RESTORE on B: the capture and no processes
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,11) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
shown: 3 clicks, headline from nobody: 0
SAME: the frozen screen on B and the screen on A at the capture
-- click and refresh the frozen one:
(user,10) -> panel: CLICK provider=harbor
(user,11) -> panel: REFRESH
SAME: the frozen screen before and after the clicks
(panel,10) -> rail: SUB epoch=2
(panel,12) -> rail: SUB epoch=3
(user,10) -> panel: CLICK provider=harbor
(user,11) -> panel: REFRESH
pending: 4

== LIVE RESTORE on B: the same capture and three fresh processes
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,11) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
(panel,19) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3
shown: 3 clicks, headline from rail: 21
-- in flight:
pending: 0
-- the panel's journal (5-7: both clicks, the late harbor bulletin; 8-9: rail's two replies):
0: (user,2) CONFIG role=2 v0=0
1: (user,5) CLICK provider=harbor
2: (harbor,4) DATA epoch=1 rev=2 value=11
3: (user,6) REFRESH
4: (harbor,6) DATA epoch=1 rev=3 value=11
5: (user,7) CLICK provider=rail
6: (user,8) CLICK provider=rail
7: (harbor,8) DATA epoch=1 rev=4 value=12
8: (rail,4) DATA epoch=2 rev=2 value=21
9: (rail,6) DATA epoch=3 rev=2 value=21

== B: go on: refresh, rail publishes, click harbor, harbor publishes
(user,10) -> panel: REFRESH
(user,11) -> rail: PUB value=22
(user,12) -> panel: CLICK provider=harbor
(user,13) -> harbor: PUB value=13
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,11) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
(panel,19) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3
(panel,23) PATCH clicks=3 headline=rail value=21 rev=3 epoch=3
(panel,25) PATCH clicks=3 headline=rail value=22 rev=4 epoch=3
(panel,27) PATCH clicks=4 headline=nobody value=0 rev=0 epoch=4
(panel,29) PATCH clicks=4 headline=harbor value=12 rev=4 epoch=4
(panel,31) PATCH clicks=4 headline=harbor value=13 rev=5 epoch=4
shown: 4 clicks, headline from harbor: 13
j.1 99b0b3717703a2cd
j.2 9b3bf389167893c4
j.3 5258acd0aea91974
SAME: journals of the three vats, control on A and captured-then-restored on B
SAME: screen, control on A and captured-then-restored on B

== LIVE RESTORE here (arm64): the same capture, then the same further inputs
shown: 4 clicks, headline from harbor: 13
SAME: screen, control on A and restored here

== WHERE RUNS NEED NOT AGREE: the same user inputs on A with rail never paused
DIFFERENT: journals, control and never-paused
DIFFERENT: screen, control and never-paused
5,6c5,7
< (panel,13) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
< (panel,19) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3
---
> (panel,13) PATCH clicks=2 headline=rail value=21 rev=2 epoch=2
> (panel,15) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
> (panel,17) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3

== REORDERED DELIVERY: the capture restored on B with every vat taking the highest (sender,index) first
DIFFERENT: screen, control and reordered restore
8d7
< (panel,25) PATCH clicks=3 headline=rail value=22 rev=4 epoch=3
-- rail's journal in the reordered restore:
0: (user,1) CONFIG role=1 v0=20
1: (user,4) PUB value=21
2: (panel,12) SUB epoch=3
3: (panel,10) SUB epoch=2
4: (panel,20) POKE epoch=3
5: (user,11) PUB value=22

== KILL AND RESTART the panel on A in the middle (kill -9 after the first inputs), deduplication on
SAME: screen, control and panel killed and restarted

== TOOTH 1: the same kill and restart with VAT_NODEDUP=1 (emit never suppresses a message already sent)
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,9) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,13) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,15) PATCH clicks=1 headline=harbor value=11 rev=2 epoch=1
(panel,19) PATCH clicks=1 headline=harbor value=11 rev=3 epoch=1
(panel,23) PATCH clicks=1 headline=harbor value=11 rev=4 epoch=1
(panel,25) PATCH clicks=2 headline=nobody value=0 rev=0 epoch=2
(panel,27) PATCH clicks=3 headline=nobody value=0 rev=0 epoch=3
(panel,33) PATCH clicks=3 headline=rail value=21 rev=2 epoch=3
(panel,37) PATCH clicks=3 headline=rail value=21 rev=3 epoch=3
(panel,39) PATCH clicks=3 headline=rail value=22 rev=4 epoch=3
(panel,41) PATCH clicks=4 headline=nobody value=0 rev=0 epoch=4
(panel,43) PATCH clicks=4 headline=harbor value=12 rev=5 epoch=4
(panel,45) PATCH clicks=4 headline=harbor value=13 rev=6 epoch=4
shown: 4 clicks, headline from harbor: 13
DIFFERENT: screen, control and kill-and-restart without deduplication

== TOOTH 2: an inconsistent capture: the panel's log from after rail's bulletin, rail's and the user's from before it
(user,0) -> harbor: CONFIG role=1 v0=10
(user,1) -> rail: CONFIG role=1 v0=20
(user,2) -> panel: CONFIG role=2 v0=0
(user,3) -> panel: CLICK provider=rail
(user,4) -> rail: PUB value=77
-- the restored screen:
(panel,3) PATCH clicks=1 headline=nobody value=0 rev=0 epoch=1
(panel,5) PATCH clicks=1 headline=rail value=20 rev=1 epoch=1
(panel,7) PATCH clicks=1 headline=rail value=77 rev=2 epoch=1
shown: 1 clicks, headline from rail: 77
-- everything the user ever sent in the restored world:
(user,0) -> harbor: CONFIG role=1 v0=10
(user,1) -> rail: CONFIG role=1 v0=20
(user,2) -> panel: CONFIG role=2 v0=0
(user,3) -> panel: CLICK provider=rail
-- rail's journal in the restored world:
0: (user,1) CONFIG role=1 v0=20
1: (panel,2) SUB epoch=1
-- refresh the restored world:
(user,4) -> panel: REFRESH
shown: 1 clicks, headline from rail: 77
-- what rail sent in the restored world:
(rail,0) -> nobody: (null)
(rail,1) -> nobody: (null)
(rail,2) -> panel: DATA epoch=1 rev=1 value=20
(rail,3) -> nobody: (null)
(rail,4) -> panel: DATA epoch=1 rev=2 value=20
(rail,5) -> nobody: (null)
-- the panel's journal:
0: (user,2) CONFIG role=2 v0=0
1: (user,3) CLICK provider=rail
2: (rail,2) DATA epoch=1 rev=1 value=20
3: (rail,4) DATA epoch=1 rev=2 value=77
4: (user,4) REFRESH
pending: 0

== TOOTH 3: one byte of the panel's journal changed in the capture (the route of the first click), restored on B
vat 3: replay diverged: message (3,2) in the spool is not what this journal produces
shown: 3 clicks, headline from nobody: 0
-- in flight:
(rail,4) -> panel: DATA epoch=2 rev=2 value=21
(rail,6) -> panel: DATA epoch=3 rev=2 value=21
pending: 2
DIFFERENT: screen after restore, true capture and capture with one byte changed
```

## What this shows

- **Capture is logs only.** The capture is the three journals and the spool, 43 small files, copied while
  the processes were stopped by SIGSTOP; then the processes were killed. No heap or process image crosses.
- **Live restore.** Three fresh processes on B rebuilt their states from the journals. The two `SUB`s that
  were in flight to rail at the capture were delivered there; rail's replies came back; the panel refused the
  first (epoch 2, superseded by the second click) and admitted the second, so the rail headline arrived on B.
  Both clicks counted (`clicks=3`). The late harbor bulletin (`DATA epoch=1 ... value=12`, record 7 of the
  panel's journal) was consumed and produced no patch: it is from the route the clicks replaced.
- **The same button reaches a different resident.** The `REFRESH` before the capture went to harbor (record
  3, answered by harbor); the same message after the restore went to rail (rail's `rev=3`).
- **What is compared with the control.** The control ran the same user messages on A with the same pause of
  rail and no capture. Compared: the SHA-256 of each of the three journals, and the full `screen` output
  (every message to 254, in the panel's emit order). Both are equal for B and the screen is equal for the
  Mac. Equal journals mean each vat consumed the same records in the same order; given that, equal output is
  what determinism of a vat in its journal predicts, and the run confirms it across machines and instruction
  sets.
- **Where runs need not agree.** Delivery order is not fixed by the user's messages. With rail never paused,
  rail answers the first click before the second arrives, so the panel shows rail's reading between the
  clicks: one more patch, different journals, the same final line. With delivery order reversed after the
  restore, rail consumes `SUB epoch=3` before `SUB epoch=2` and is left holding the stale epoch, so its later
  publication (value 22) is refused by the panel. That is a property of the board as specified (a source
  keeps the epoch of the subscription that arrived last, not the newest), found by this run, not a
  transport fault.
- **Frozen restore.** The same capture on B with no process shows the screen as it was on A at the capture,
  and clicks injected into it stay pending and change nothing.
- **Kill and restart.** The panel killed with SIGKILL and restarted mid-run gives the control's screen.
- **Tooth 1.** With `VAT_NODEDUP=1` the same kill and restart sends the panel's earlier messages again under
  new names: the screen repeats three patches and harbor is poked twice (its revisions end at 6, not 5).
- **Tooth 2.** A capture that is not a consistent cut (the panel's log from after rail's bulletin 77, rail's
  and the user's logs from before the user published it) restores to a screen showing `headline from rail:
  77` in a world where the user never published 77 and rail holds 20. It cannot heal: refreshed, rail sends
  its true reading as message (rail,4), a name the panel's journal already holds for the lost bulletin, so
  it is never delivered and nothing is pending.
- **Tooth 3.** One byte of the panel's journal changed in the capture: on replay the panel's third message
  differs from the one in the spool, the process reports it and exits, and the restored screen never gets
  the rail headline.

## What this does not show

- The capture was taken while the vats were idle or stopped between turns. A capture taken in the middle of a
  turn (after `jput`, before both emits) is handled by the same replay, and the SIGKILL of the panel exercises
  replay, but no run here placed a capture or kill inside a turn deliberately.
- A message received but not yet journalled when the process dies is delivered again (it is still
  unacknowledged); nothing here measures that window.
- The capture copies files while processes are stopped. Copying under running processes would need the copy
  to be a consistent cut (tooth 2 is what goes wrong otherwise); no protocol for taking one live is here.
- Byte counters wrap at 256 (clicks, epochs, revisions); message indices stop at 65535 per sender per run.
- The screen is a list of patches printed by a tool, not a display.
- `board_prog` is raw CakeML abstract syntax. It is to be replaced by the program generated from the pure
  function `board_turn` (`../hol/board/boardTurnScript.sml`) by the generic host construction (`deep/hol/host`)
  when that lands; until then the agreement between the two is proved only on the records below.

## Where the bytes come from, what is proved, what is assumed

`board.x64.S` and `board.arm8.S` are written by the HOL builds of `../hol/boardc/boardCompileX64Script.sml`
and `boardCompileArm8Script.sml` (the compiler evaluated in the logic on the term `board_prog`; HOL4
`a9846ebe`, CakeML `ed31510b`). SHA-256 of the checked-in files, equal to what the build wrote:

    eef75617f5ee2679f0dd1ade8b5167b82f894cace962b8411fa264e5b4f18113  board.x64.S
    733484554424ccb5cff85af821571b4a8eff42f452761e198857c799d46e44cd  board.arm8.S

Theorems (no `cheat`):

- `boardTypeTheory.board_prog_infertype`, `board_prog_infers`: the type inferencer succeeds on `board_prog`.
- `boardCompileX64Theory.board_x64_compiled_thm`: `compile x64_config (set_oracle x64_backend_config
  board_x64_oracle) board_prog = SOME (board_x64_code, board_x64_data, board_x64_info)`, 71780 code bytes;
  `boardCompileArm8Theory.board_arm8_compiled_thm` likewise, 58528 code bytes; `board_x64_loadable`,
  `board_arm8_loadable` as for `vat_prog`.
- `boardRunTheory.panel_run`, `source_run`: by evaluating CakeML's small-step semantics on `board_prog`, the
  program fed ten records as a panel (configure, click harbor, harbor's reading, two clicks on rail, the late
  harbor bulletin, rail's stale and current replies, a repeated revision, refresh) and seven as a source
  emits exactly the listed 61-byte messages, stated as `mrun (itree_semantics board_prog) records outputs t`.
  `panel_run_turn`, `source_run_turn`: those outputs are `board_run board_s0 records`, the pure turn function
  folded over the records.

Not proved here: that `board_prog` follows the journaling discipline for all inputs (`vat_tree`), and that
it agrees with `board_turn` on all records. Assumed: `board_ffi.c` behaves as described at its head (in
particular that `link(2)` is atomic and that files in the spool are never changed), the assembler, linker
and loader, the modelled instruction sets, and that the copied capture is what was on A's disk.
