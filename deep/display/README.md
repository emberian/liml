# The display

A scene of surfaces owned by residents, composited by the painter's algorithm, hit-tested, redrawn by damage,
with pointer and key events routed along wires that are part of the scene. It is one CakeML program,
`display_prog`, written as HOL functions (`../hol/display`), translated to CakeML (`../hol/displayProg`),
hosted as a vat by `../hol/host`, and compiled inside the logic for x64 and arm8 (`../hol/displayc`). The
files `display.x64.S` and `display.arm8.S` here are the outputs of that compilation.

## Run it

```sh
./build.sh && ./display          # in a terminal at least 80x24 with mouse reporting (xterm, iTerm2, kitty, ...)
```

- Left click on the blue pad: its resident counts the click.
- Left click on `[ rewire the pad ]`: the pad's wire is reinstalled with the other resident as peer. The same
  cells now belong to another resident, which draws its own colour and count; later clicks go to it.
- Click the `type>` field and type. Keys go to the focused surface's peer.
- Right-button drag moves a surface and raises it. The `note` has a transparent hole: a click through the
  hole reaches the surface below it, a click on its frame does not.
- `ctrl-R` revokes the peer of the focused surface (it is no longer sent events and its updates are refused),
  `ctrl-G` grants everything again, `ctrl-T` raises the focused surface, `ctrl-C` ends the process.

Kill it any way you like (`kill -9` from another terminal) and start `./display` again, here or on another
machine with the file `display.journal` copied over: the screen comes back, the pad is still wired to
whichever resident it was wired to, the counts and the text are there, and the next click continues. The
journal is the image. `DISPLAY_JOURNAL` names it.

`./demo.sh` does this without a person: a control run, a run killed with SIGKILL half way, a second process on
the journal (`DEMO_REMOTE=<host>` builds and runs it on another machine), a cell-by-cell and colour-by-colour
comparison of the two screens, and a tooth (one journal byte changed must change the screen).
Recorded 2026-11-28, first process on an arm64 laptop, second on an x86_64 server:

```
== first process: first half of the input, then kill -9
killed pid 10181; journal is      128 bytes (2 records)
== second process: the journal, then the second half of the input
built ./display (x64)
      res 12  clicks 3  note
     [ rewire the pad ]  now: resident 12
     type> still here_
SAME SCREEN: resumed = uninterrupted
the pad shows resident 12 with 3 clicks: 1 before the kill, 2 after, none went to resident 11
== tooth: one journal byte changed (the click on the rewire button misses it)
tooth ok: the changed journal gives a different screen
```

## What is proved

All built against HOL4 `a9846ebe` / CakeML `ed31510b`, no `cheat`. `dturn` is the function the vat runs on
each journal record; `compose` paints whole surfaces bottom-up; `visible` is the specification.

| Where | Theorem | Says |
|---|---|---|
| `hol/display` | `compose_visible` | `x < w ∧ y < h ⇒ (EL x (EL y (compose w h surfs)) = SOME (i,c) ⇔ ∃s. visible surfs (x,y) s c ∧ s.sid = i)`: the painted frame shows surface `s` at a cell exactly when `s` has a cell there (inside its window, after scrolling, not transparent) and every surface above it has none. |
| | `redraw_compose` | `redraw w h (compose w h old) old new = compose w h new`: patching only the damaged rectangles equals a full redraw. |
| | `dturn_inv`, `reachable_frame` | After any journal the frame the display holds, patches and hit-tests against is `compose` of the scene it reached. The incremental state never drifts. |
| | `press_reaches_visible` | `inv st ∧ x < st.wd ∧ y < st.ht ∧ b ≠ 2 ⇒ (MEM r (MAP FST (SND (handle_event st (Press b x y)))) ⇔ ∃s c. visible st.scene (x,y) s c ∧ s.wire.ipeer = SOME r ∧ ¬MEM r st.revoked)`: a press is delivered to `r` exactly when `r` is, at that moment, the unrevoked peer of the surface whose cell is visible there. |
| | `event_one_delivery`, `event_keeps_residents` | An input event goes to at most one resident, steps no resident and changes no wire. |
| | `rewired_route_never_reappears` | After a rewire of surface `i`, an update stamped with an older epoch is refused after any later journal, from any sender. |
| | `revoked_stays_silent`, `revoked_update_refused` | For a whole turn (pending deliveries included) nothing is emitted to a revoked resident, its state is not stepped, it stays revoked unless the console grants, and its updates change nothing. |
| | `screen_follows`, `dturn_screen` | A grid that applies the cell writes of a turn to the old frame is the new frame. |
| `hol/host` | `host_prog_host_tree` | For any translated `turn`, `init`, `boot`: `itree_semantics (host_prog P ..)` is the journaling vat whose resident is that function. |
| `hol/displayProg` | `display_prog_vat_tree` | `vat_tree (itree_semantics display_prog)`: so the crash refinement of `hol/node`, the resume theorems and the cuts of `../screenshot` apply. |
| | `display_vat_frame` | `EVERY rec_ok J ∧ D = dturns dinit (MAP rec_nums J) ⇒ ∃t'. mrun (itree_semantics display_prog) J (MAP str_bytes dboot_str ++ run_outs dturn_str dinit_st J) t' ∧ host_tree dturn_str D [] t' ∧ D.frame = compose D.wd D.ht D.scene`: on any journal the program emits `dturn` folded over it and continues as the host of `dturn` in a state whose frame is the composition of its scene. |
| `hol/displayc` | `display_prog_safe` | The program passes the type inferencer in the logic, so it never reaches a type error. |
| | `display_arm8_x64_resume` | The arm8 machine was stopped after any run; the x64 machine started on the journal either runs out of memory or pauses in a state whose remaining behaviour prunes the same source residual. Hypotheses: the machine configurations and `installed`. |

How much is this? `compose_visible` and `top_visible` are the textbook correctness of the painter's
algorithm, and `screen_follows` is a list lemma; they would be shallow alone. They carry weight because
`display_vat_frame` ties them to `itree_semantics` of the program that is compiled and run, and because the
frame they describe is the one the hit test reads. The harder parts are the invariant through `drain`
(residents reacting to deliveries inside a turn, rewiring the scene they are drawn in) and the host bridge
from translator certificates to small-step interaction trees.

## Focus, capture and delivery order

Specified in `handle_event_def` and `drain_def`: a press focuses and captures the surface it hits; motion and
release go to the capturing surface wherever the pointer is, through the wire as it is at that moment; keys
go to the focused surface; deliveries are made first-in first-out, a built-in resident's replies are applied
before the next delivery, and a delivery is dropped if its target is revoked at the moment of delivery.

## What the machine is trusted for

The `display` link of `machine/` (Rust; it replaced `display_ffi.c`, now in `attic/c`; contract and tests in
[design/MACHINE.md](../../design/MACHINE.md) section 15) is trusted to: read and append 64-byte journal records durably and in order;
hand terminal input bytes over unchanged as the payload of a console record (it does not interpret them);
write the bytes of messages addressed to 254 to standard output unchanged and drop the others; and put the
terminal in raw mode. It decides nothing about the screen or the routing. Also trusted: the terminal, to
implement cursor positioning, 256-colour background and printing a byte as `put` models them (`render_op`);
the assembler, linker, loader and hardware (`installed`); and that the `.S` files are the bytes of the
compile theorems.

## Open

[OPEN.md](../../OPEN.md) at the root, item O21 (and O20 for capturing it).
