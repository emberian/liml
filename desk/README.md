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
