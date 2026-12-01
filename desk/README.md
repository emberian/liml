# desk: what a person sees and touches

The graphics, the shell and the first residents of the machine of `design/G3.md`. Reworked on 2026-12-01
after the owner's correction ("the G3 is the bar, not the point"): the first version was a classic desktop
drawn by ML with the machine's verbs as menu labels. That is gone. The graphics layer under it is kept.

**The rule now: the interface is made of what the machine is.** A vat journals its input, so every surface
carries its journal along its edge. A resident's code and state are data, so every surface has a back. A
reference is a capability, so it is a wire you can see and pull off. A request can be pending, so a strand
is a thing that sits there waiting. Effects on the world can be held, so there is a gate with envelopes at
it. A cut can be named, so a moment is an object. A fork is two systems, so it is two desktops.

![everything opens](preview/living1.png)

*`preview/living1.png`. Top: who is present and the machine's own journal. "Read Me" is a surface from the
front: the folded corner turns it over, the counts are the wires it holds and the strands it has waiting,
the bottom edge is its journal. "Chores" is turned over in place: state, verbs, code, wires (one cut),
a strand waiting for another resident, what is proved of it, and its journal scrubbed to record 57 with the
state shown as it was then. The compositor is turned over too, caught with `grab = 4`: a drag in progress
is state, so a capture now resumes mid-drag. The opener that draws these backs is turned over by itself.
Moments sit at the right; the gate along the bottom holds two outputs. Drawn by the HOL definitions; the
values on the backs are written into the scene, not read from a running machine.*

![a fork is two living desktops](preview/living2.png)

*`preview/living2.png`. One moment, two futures, both taking input (a participant in each). The right one
sorted and printed; its print waits at its gate. Keeping one is undo of the other. Each branch is one
surface, and the compositor's tree clips a whole desktop to it.*

## LIVE (2026-12-01): one command, and exactly what is real

    desk/run.sh                 # a 1024x768 window; close it to stop; run again to resume from the journals
    desk/run.sh DIR new         # a fresh machine directory
    desk/res/check.sh           # the residents through the Res type checker (0 refused)

(If `res/hol` is mid-edit in the shared tree and does not derive, build `res` and `resboot` from a clean
checkout and pass `RES_BUILD=<dir holding them>`.)

**Real, run on arm64 macOS** (the Res vat `res/build/res` under `g3 run`, residents of `desk/res` installed
by an Install frame, `desk_prim` wired through `resExt`):

- Mouse and keyboard drive it: drag a bar, resize at the lower right, press a corner to turn a surface
  over, type in a note. Seats 1 to 3 (`g3 seat DIR SEAT KIND X Y CODE CH`) each have their own pointer,
  drawn by the shell, and their own held gesture: this is also how an agent takes part.
- Every back is read from the kernel when drawn: `Meta.state`, `Meta.source` (verbs and code),
  `Meta.pending` (strands), the references in the state with liveness from `Ctl.facets` of the vat that
  holds each facet, `Ctl.history`/`Ctl.record` (the strip and the record line, decoded by `prim
  rec_text`), and theorem status from the image's own table (`prim theorems`). The only thing written by
  hand is which theorem names go with which class (`about`, a field of the opener, visible on its back).
- The opener opens the compositor, the shell, the gate and itself.
- The Keeper is a vat of its own, spawned from the installed program. The Counter's request to it is a
  strand on the Counter's back until a person presses Yes or No on the Keeper.
- Code edited on a back: press a verb, press its code, edit, Command-Return. `Meta.install` upgrades the
  running resident. Run through in `resSim` with recorded input: the Keeper upgraded to answer `By 2`;
  the Counter's strand shown `parked By 2`; its upgrade refused with `event#1 is waiting and has no case
  for By`; accepted with the arm, the parked reply delivered (n = 3).
- kill -9 of the console vat in the middle of a drag: the launcher restarts it, the journal is replayed,
  the screen is rebuilt, and the drag continues (the window stays in the hand until the next press).
  Done on this machine with seat 1; not done on a second machine.

**Written, type-checked, NOT working yet** (they need the kernel changes peer `meta` has agreed to land:
views pass in a branch, records reaching a fork before go_live are kept, `Ctl.revoke`, `Ctl.held` with
destinations):

- Letting go of a journal strip asks the past (`Ctl.fork_at`, the fork's own `Meta.state`, then RETIRE).
  On today's kernel the question is not answered: the back says "asking the past..." and stays so, and a
  fork process is left running. Until then the strip shows the real record under the knob, with the
  state of NOW, and says so.
- Command-M keeps a moment (a card: a record count). Command-F forks; pressing a moment forks as it was
  then; the fork is given a viewport (system port op 2, in `machine/`). On today's kernel the fork holds
  its video, so its window stays black. Command-K (keep the branch), pressing a branch card (drop it) and
  the gate's envelopes are untested for the same reason.
- Command-S in Read Me tells the store to keep the text (works in the trunk; held-at-the-gate untested).

**Not written**: pulling a wire off (needs `Ctl.revoke`); wires drawn between surfaces; resume on another
machine (ask `netstore`); a clock in the trunk bar.

**Found in the checker**: `solve_defer` settles deferred sends in one pass, latest first, so a send to the
result of a not-yet-typed projection is refused though typable. The residents were restructured around
it (window records reached through `get`); `meta` is changing `settle` to oldest-first to a fixpoint.
Everything else the checker refused was the residents' fault: they were written against Meta and Ctl
interfaces that do not exist, restricted surfaces with a tag (which replaces the surface's number), and
read input bytes at the wrong offsets.

## What each thing on screen is

| On screen | Is | Look (`hol/lvLookScript.sml`) | Resident (`res/`) |
|---|---|---|---|
| a surface, front | what the resident draws | `look_surface`, `surface_part` | `shell` in `living.res` |
| a surface, back | the resident: `Meta.state`, `verbs`, `source`, `holds`, `pending`, `proved` | `look_open` | `opener` draws it on the surface's own frame |
| the strip on every surface | its journal; the knob is `state_at n` | `look_strip`, `strip_at` | `shell`: drag scrubs, release returns to now |
| a wire | a reference held; cut is a revoked facet | `look_wire`, `wire_rows` | `opener.cut` |
| a strand | a pending request | `look_strand`, `strand_rows` | read from `Meta.pending` |
| a moment | a named cut of everything, restorable while the original runs | `look_moment` | `shell.moment`, press: `Ctl.restore` |
| two desktops | a fork; choosing is undo | `look_branch` | `shell`: `Ctl.fork`, `Ctl.keep` |
| the gate | world effects held | `look_gate` | `gate` |
| a second pointer | another participant | `look_seat`, `look_trunk` | needs seats from `machine` |

The shell, the compositor, the gate, the store's catalog and the opener each ask the shell for a window
and hand it their own `Meta` facet, exactly as a note does. So each has a corner, and the opener's power
over any of them is that facet and nothing else. There is no menu bar: a resident's verbs are on its back.

"What is proved" is per resident: the compositor's back lists `compose_painter`, `cstep_frame`,
`hit_inverse` as written and unbuilt, `compose_visible` as proved (for the cell display), and `prim frame`
as running unproved. Today those lists are data a resident would answer from `Meta.proved`; tying them to
the build record is asked of `res` (below).

## The layers

| | Where | State |
|---|---|---|
| Graphics: rows, regions, pictures, the span contract, the tree compositor, hit test, damage, text, the font, opcode pictures, the video encoder | `hol/qd*Script.sml` | Definitions RUN on the Mac (HOL rendered to CakeML by `res/derive`); theorems UNBUILT (`BUILD-QUEUE.md`) |
| The look of the living machine | `hol/lvLookScript.sml` | runs; no theorems |
| Buttons, fields, scroll bars, icons (still used inside surfaces); the old window frame and menus, no longer used by any resident | `hol/tbLookScript.sml` | runs; the unused part is to be deleted when the shell runs |
| Library table for the resident language | `hol/deskPrimScript.sml` (`desk_prim`) | runs |
| Compositor (mechanism only), clipboard | `res/toolbox.res` | parses; not type-checked, not run |
| Shell, opener, gate | `res/living.res` | parses; not type-checked, not run |
| Notes, a catalog and its view, the boot object | `res/notes.res`, `res/desk.res` | parses; not type-checked, not run |

The statements about pixels and routing are unchanged: `compose_painter`, `cstep_frame`, `hit_inverse`,
`hit_none`, `press_exact`, `rgn_row_has`, `char_at_caret`, `wrap_flat` (all unbuilt).

## What it needs that does not exist yet (asked on the bus)

From `res`: a `Meta` facet on every object with `state`, `state_at n`, `source`, `verbs`, `holds`,
`pending`, `history`, `record n`, `proved`, and `cut k` (revoke the k-th held reference); a `Ctl` facet with
`mark`, `restore` (under new ids, the original still running), `fork`, `keep`, `held`, `released`; the
machine's own definitions and theorems, with built or unbuilt, readable from inside the image.
From `machine`: input seats, so several participants each have a pointer; a viewport per branch so two
compositors share the screen; the launcher starting a branch from a named cut while the trunk runs;
events after a restore delivered to the restored vats, so a drag caught mid-way continues.

## Run

    desk/preview/preview.sh out.bmp living1     # or living2, or scene (the earlier classic desktop)
    desk/preview/preview.sh check               # damage redraw against full redraw; hit test
    desk/res/check.sh                           # the residents through the language's own parser

## Not done

A live desktop driven by a mouse (the residents have not run). The backs show nothing real until `Meta`
answers. Editing code on a back (install, with the owed cases listed). Wires drawn between surfaces by a
resident (the look exists; the shell does not yet lay them out). Dragging a moment to another machine.
Agents as participants. Anti-aliased text.
