# desk: the graphics, the toolbox and the desktop of the fantasy G3

What a person sees and touches on the machine of `design/G3.md`: a QuickDraw in ML, a toolbox and window
manager written as residents, a Finder and a first application. Peer `machine` owns the devices, peer
`res` the resident language and the route by which ML runs on a Mac before the build boxes are free
(`res/derive`: HOL definitions rendered to CakeML and compiled by the release compiler).

![the desktop, drawn by the HOL definitions of desk/hol](preview/desktop.png)

That picture is not a mock-up. `preview/preview.sh` derives `desk/hol` to CakeML, builds the scene of
`preview/scene.cml` from the same library functions the residents call, composes it, and applies the
spans. It is also not yet the live machine: see "What runs".

## The parts

| | Where | What it is |
|---|---|---|
| Scan lines | `hol/qdRowScript.sml` | rows of spans; intersection, difference, union; scanning a predicate |
| Regions | `hol/qdRegionScript.sml` | rectangles, ovals, rounded rectangles, polygons, glyph runs, their algebra, translation, doubling; lines and frames as regions |
| Pictures, the device contract | `hol/qdPictScript.sml` | paints (solid, 8x8 pattern, image), transfer modes (Copy, Or, Xor, Bic, Blend), what a picture means at a pixel; `span_app`, the one thing the Rust framebuffer is trusted to do |
| The compositor | `hol/qdSurfScript.sml` | a tree of surfaces with regions as shapes; painter's specification; layers; spans; damage; hit test; offscreen buffers |
| Text | `hol/qdTextScript.sml`, `hol/qdFontScript.sml` | layout as a function of string and font; caret hit test; word wrap; bold by smearing; the system font, drawn for this machine, as data |
| Pictures as opcodes | `hol/qdDrawScript.sml` | what residents send: a list of (name, numbers, strings), as a QuickDraw picture was; the surface table; the encoder for machine's video port |
| The look | `hol/tbLookScript.sml` | window frames, buttons, check boxes, radio buttons, scroll bars, fields, the menu bar, pull-down menus, icons; and the geometry of each (which part of a window is here) |
| Library table | `hol/deskPrimScript.sml` | the functions above as `prim f (...)` of the resident language |
| Compositor, window manager, clipboard | `res/toolbox.res` | residents. The compositor has mechanism only (table, routes, compose, hit, deliver). The window manager is policy and holds the root surface: drag, resize, zoom, collapse, layering, the menu bar, command keys, the author key |
| Notes | `res/notes.res` | a text editor: caret, selection, cut copy paste, wrap that follows the window |
| Finder, About, boot | `res/desk.res` | icons over a catalog, trash with undo, an About box that lists what is proved |

## The line between proved and trusted

`design/G3.md` S4 put it at the span. It is still there, and narrower: the device is told
`(y, x0, x1, paint, mode)` and nothing else. It does not clip to windows, order anything, or own a font:
text is a region whose spans come from glyph bitmaps in the image (`rgn_row_has` covers it).

The statements, all in `hol/qdSurfScript.sml` and `hol/qdTextScript.sml`, all UNBUILT:

- `compose_painter`: the spans of a frame, applied to any buffer, give the painter's specification of the
  surface tree (`forest_at`, with every child clipped to its ancestors' regions) at every pixel of the
  screen and change nothing outside it.
- `cstep_frame`: the compositor's step from the last frame's layers to a new tree emits spans that, applied
  to the last frame, give the specification of the new tree at every pixel, and equal a full redraw.
- `hit_inverse`: if every surface painted its shape with its own number, the number on the screen at a
  pixel would be the one the hit test returns there. `hit_none`: where it returns nothing, nothing painted.
- `press_exact`: a press goes to the holder the board lists for that surface; with the author key, to the
  inspector and to nobody else.
- `char_at_caret`, `width_append`, `text_has_append`, `wrap_flat`: text layout is a function of the string
  and the font; finding the character under a point inverts it; wrapping loses no character.

They generalise `compose_visible`, `redraw_compose`, `press_reaches_visible`, `living_frame` and
`living_press` (which are proved, for an 80 by 24 grid of cells and a flat list of rectangles) and reuse
their shape: a top-down specification, a painter that goes bottom-up, damage as the boxes of the layers
that changed.

## What runs, exactly

| | State |
|---|---|
| The definitions of `desk/hol` | Run on the Mac as CakeML through `res/derive`. A full 1024 by 768 frame is about 10,000 spans and 140 KB of video commands, computed in under 0.2 s; a window-drag frame in about a millisecond. Checked by eye and by `preview`'s comparisons (damage redraw equals full redraw on a moved window; hit test against the picture). |
| The theorems of `desk/hol` | Unbuilt. Nobody has run HOL on them. `BUILD-QUEUE.md`. |
| The residents of `desk/res` | They parse with the language's own parser (`desk/res/check.sh`: 33 items). They have not been type-checked or run: the resident language machine did not execute objects yet when they were written. They will need corrections when it does. |
| A desktop a person can drive with the mouse | Not yet. It needs the residents running on `res`'s machine and `machine`'s framebuffer window; both were in progress. |

Run the picture: `desk/preview/preview.sh out.bmp` (needs `make -C res` once for the compiler and
`res-derive`).

## What is not here

Outline fonts and anti-aliased text (the device has `Blend`, the regions have no coverage); pictures inside
pictures; sound beyond a click on each command; printing; drag and drop between windows; hierarchical
menus (the look has the arrow, the window manager does not open them); the inspector's window (the
author key routes to an inspector that is not written); system undo as two futures side by side, and
sending a live window to another machine, both of which wait for fork and the network as residents.
