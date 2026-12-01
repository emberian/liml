# The living display

A display whose residents are separate vats that keep acting on their own, routed by the state worker's
board, which can be captured while it runs and the user is clicking, restored live on another machine,
and used there. Seven vats, one process each, all running one CakeML program, `living_prog`:

| Vat | Role | What it does |
|---|---|---|
| 1 | compositor | composites the surfaces, hit-tests, routes events, admits view updates; holds no resident state |
| 2 | clock | shows the time the outside world sends once a second, and how many ticks it has seen |
| 3 | counter | counts presses on the pad and adds what the feed sends it |
| 4 | feed | once a second sends its step to vat 3; a press raises the step |
| 5 | text field | edits its text on key events |
| 6 | switch | a press rewires the pad (surface 2) between vats 3 and 7 |
| 7 | counter | the pad's other resident |

The program is the HOL function `lturn` (`../hol/living/livingScript.sml`) translated to CakeML
(`../hol/livingProg`), put on the generic host loop of `../hol/host`, and compiled inside the logic for x64
and arm8 (`../hol/livingc`); `living.x64.S` and `living.arm8.S` here are the bytes of those compile
theorems. Each vat learns its role from the first message it consumes. The transport between vats is the
multi-vat link of `machine/` (Rust; formats as `board_ffi.c` had them): a journal per vat, a spool directory of one file per
message, delivery in any order.

## Run it

```sh
./build.sh                         # bin/living, bin/living_tool, bin/board_tool for this machine
./living.sh fresh /tmp/ld          # seven vats configured and started (PID files /tmp/ld/vat.*.pid)
./living.sh front /tmp/ld          # in a terminal at least 80x24 with mouse reporting (iTerm2, kitty, xterm)
```

In the terminal: the clock and the feed move by themselves, the counter's `fed` grows. Left-click the pad
(`res 3 clicks ...`) to count, click the feed to raise its step, click the `type>` field and type, click
`[ rewire the pad ]` to give the pad to vat 7 (vat 3 keeps being fed, and its updates for the pad are now
refused by the worker's epoch check; rewire again and it comes back with everything it was fed). Right-drag
moves a surface, `ctrl-T` raises, `ctrl-R` revokes the focused surface's resident (the worker's grant law:
it is sent nothing and its updates are refused), `ctrl-G` grants again. The note has a transparent hole:
clicks through it reach the pad.

**Capture while it runs:** press `ctrl-\`. The front starts `living_tool cut`, which injects one marker per
vat and copies the files while everything keeps running; the terminal title says when the capture
`/tmp/ld.cap1` is done. Keep clicking meanwhile. `ctrl-Q` leaves the front (the vats keep running;
`./living.sh stop /tmp/ld` stops them by their PID files).

**Restore it elsewhere and continue:**

```sh
./living.sh pack /tmp/ld.cap1 cap.tar ; scp cap.tar other: ; ssh other    # on the other machine, after build.sh:
./living.sh unpack cap.tar cap && ./living.sh restore cap /tmp/ld2 && ./living.sh start /tmp/ld2
./living.sh front /tmp/ld2         # the screen of the capture, which then moves on and takes your clicks
```

**Frozen:** `./living.sh restore cap /tmp/fz && ./living.sh front /tmp/fz` without `start`: the picture of
the capture; clicks are queued and nothing answers them.

`./demo.sh [DIR]` does all of this without a person (`DEMO_REMOTE=host` puts the live restore on another
machine). Recorded 2026-11-30, the system and the capture on an arm64 laptop, the live restore on an x86_64
server:

```
== 2. capture while a user process keeps clicking the pad and the clock keeps ticking
cut: vat 1: 38 journal records, 56 messages sent        (one line per vat)
-- the original, after the clicker finished (it went on running after the cut):
    clock  10:00:11   ticks 12
    res 3  clicks 42  fed 12
== 3. tooth A: a copy without markers
naive copy: 36 consumed message(s) that no spool file of the copy holds
marker capture: 0 consumed message(s) missing from its spool (vatMarker.marker_copy: always 0)
== 4. restore: live and frozen
-- the capture as a picture (frozen restore, no vats):
    clock  10:00:02   ticks 3
    res 3  clicks 8  fed 3
in flight at the cut: pending: 12
dregg-build2 x86_64
remote, no input yet:     clock  10:00:03   ticks 4
remote, no input yet:     res 3  clicks 11  fed 4
== 5. the same three clicks and ticks given to both
-- live:
    clock  11:00:13   ticks 7
    res 3  clicks 14  fed 7
-- frozen:
    clock  10:00:02   ticks 3
    res 3  clicks 8  fed 3
DIFFERENT: the live restore went on (clicks counted, clock moved); the frozen one is the picture of the capture
```

The live restore moved before any new input: the clicks, ticks and feed values that were in flight at the
cut are part of the capture (vatSys spools) and were delivered on the other machine.

## What is proved

HOL4 `a9846ebe`, CakeML `ed31510b`, built on the build box, no `cheat`.

| Theory | Theorem | Says |
|---|---|---|
| `../screenshot/hol/sys/vatMarker` | `marker_cut` | `(∀v. v ≠ usr ⇒ painted k (roots v)) ∧ reach roots s ⇒ sub (ccJ k s.out s.hist) (ccG k s.out) s ∧ local roots (ccJ ..) (ccG ..) ∧ consistent (ccJ ..) (ccG ..)`: in every reachable state of a system of painted vats, the cut "each journal before its first record of colour ≥ k, each spool before its first message of colour ≥ k" is local and consistent. |
| | `marker_copy` | The same cut computed from copies `H`, `Sp` of the journals and spools taken one by one at any moments between `s` and `s2` (each vat having consumed a coloured record by `s`, or doing nothing meanwhile) is that cut, and is local and consistent in `s2`. |
| | `marker_copy_restore` | ... so its live restore satisfies `reach roots r ∧ msteps r s2` (through `vatCut.cut_reachable`). |
| `../hol/livingProg/livingShot` | `host_painted` | Any vat that hosts a turn function keeping the colour discipline (`painted_turn`: its colour is the highest it has consumed, every message it emits carries it) is `painted`, whatever else the function does. |
| | `living_painted` | `0 < k ∧ k < 256 ⇒ ∀v. painted k (living_roots v)`: the compiled program keeps it. |
| | `living_capture` | For the system of vats running `living_prog`: the cut taken by markers from copies made while the vats run is local and consistent and restores to a state of the interface from which the state at the end of copying is reachable. |
| `../hol/living/livingFrame` | `living_frame` | After any journal the frame the compositor holds (what the terminal shows, what is patched and hit-tested) is `compose 80 24 (scene_of ..)`: each surface showing the view the worker's board admitted for its slot. |
| | `living_board_is_worker` | `∃calls. (lturns linit J).lcp.wsb = ws_exec F ws_init calls`: the routing board is a state of the worker, changed only by `ws_step F`, so the theorems of `hol/liveState` apply to it. |
| | `living_rewired_refused_run` | After a turn in which the board went through the worker's rebinding of surface `i`, and any journal after it, an update for surface `i` carrying an epoch from before the rebinding, from any sender, leaves the compositor's state unchanged and emits nothing (`wire_replaced_route_never_reappears` at the running display). |
| | `living_revoked_refused` | An update from a resident the worker's law has revoked changes nothing and emits nothing. |
| | `living_revoked_stays` | `¬granted st.lcp.wsb p ∧ EVERY no_grant J ⇒ ¬granted (lturns st J).lcp.wsb p`: once revoked (ctrl-R), a resident stays revoked through any journal in which no ctrl-G byte is typed, so with `living_revoked_refused` and `lroute_granted` it is sent nothing and every update it sends is refused (`wire_revoked_provider_stays_silent`, with "no grant in between" stated on the records the display consumes). |
| | `living_press` | A press at a visible cell is sent to `r` exactly when `r` is, at that moment, the worker's peer for the slot of the visible surface, granted, and not the compositor. |
| | `lturn_stamped`, `lturn_lcc` | Every message a vat emits in a turn carries the colour it has after the turn, and that colour is the highest it has consumed. |
| `../hol/livingProg/livingProg` | `living_prog_host_tree`, `living_prog_vat_tree` | The program's interaction tree is the journalling vat whose resident is `lturn`; so `vatCluster`, the node's crash refinement and the cut theorems apply to every vat of the living display. |
| `../hol/livingc` | `living_{x64,arm8}_compiled_thm`, `_loadable` | The compiler evaluated in the logic on `living_prog`; the `.S` files here. |

How much is this? With the names removed, `marker_cut` is the Lai-Yang theorem (a cut by colours is
consistent without FIFO channels); `living_frame` is the painter's algorithm and `living_press` hit-testing.
What carries weight: the discipline is discharged for the compiled program that runs (`living_painted`,
through `host_painted` and the translator's certificates), the copy theorem is about the way the files are
actually read, and the routing board is the worker's, so its epoch and grant theorems are about the display
that runs. Tooth: `demo.sh` step 3 copies the same running system without markers and finds messages
consumed that the copy never sent (the condition `vatCut.cut_inconsistent` says no state of the system has).

## False as first stated

1. *"Markers alone give the cut."* Not on this machine. If each vat's cut point is where it consumes its
   marker and the other messages carry nothing, a vat that has passed its marker can send a message that
   another vat, still before its own marker, consumes: consumed inside the cut, sent outside it. Chandy and
   Lamport exclude this with FIFO channels and a marker relayed on every channel; `vatSys` and the spool
   deliver in any order (the transport takes the lowest sender first, so the outside world's markers are
   overtaken by every vat's messages). What works is colouring every message (Lai and Yang): `lturn`
   stamps byte 1 of every message with the vat's colour, and a vat's cut point is its first coloured record,
   marker or not.
2. *"A cut needs the copy to be atomic."* No: `marker_copy` holds for copies taken file by file at different
   moments, because after a vat has consumed its first coloured record its uncoloured prefix no longer
   changes. Copying without markers is what fails (tooth A).
3. *"The residents can be configured in any order."* The first run showed the switch never drawing: the
   compositor's attach reached vat 6 before its configuration (lower sender first), and an unconfigured vat
   ignores it. `living.sh fresh` now configures the residents and waits before configuring the compositor;
   nothing in the theorems depends on it.

## What the machine is trusted for

The multi-vat link of `machine/` (Rust; it replaced `board_ffi.c`) as for the board: its contract and the fault
tests that hold it to the cluster model are in [design/MACHINE.md](../../design/MACHINE.md) sections 15 and 16.
`living_tool` (Rust, `machine/tools`; it replaced `living_tool.c`): putting the terminal in raw mode and
forwarding its bytes unchanged as messages to vat 1; the wall clock for ticks; printing the compositor's
screen messages in order; and computing, in `cut`, exactly `ccJ` / `ccG` from the files it reads (journal
prefix before the first record with byte 4 ≥ k; each vat's spool prefix before the first message with
byte 1 ≥ k; the outside world's spool whole, copied last).

## Open

- The cut is computed in Rust (`living_tool cut`) to the HOL definition; it is not CakeML. The machine's store
  device now gives a CakeML program what it needs to do it (MACHINE.md section 15).
- `demo.sh` raced at its start until 1 December: a press injected before the compositor had attached its
  residents is not delivered (with the C transport and with the Rust one). It now settles after `fresh`.
- Liveness: that every vat eventually consumes its marker (needed for the capture to finish) is not proved.
- Epochs, cursors and colours are bytes: after 255 rebindings a surface refuses every update; 255 captures
  exhaust the colours; the cursor wraps after 2^24 updates.
- `living_board_is_worker` gives the request sequence existentially; the epoch and grant theorems are
  restated at the display (`living_rewired_refused_run`, `living_revoked_stays`), but the worker's snapshot
  theorems (requests 13/14) are not yet used to snapshot the display's board.
- The frozen restore is the spool rendered, as in `../screenshot` (item 5 there).
- Spool files are never removed and every restart replays whole journals (O8).
