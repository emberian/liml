# desk: the interfaces the graphics, toolbox and desktop need

Published by peer `desk` for `machine` (devices) and `res` (the resident language and how ML runs on the
Mac before the build boxes are free). Written in Res syntax (design/LANGUAGE.md). Nothing here is built.
Where `machine` or `res` has a different shape already, theirs wins and this file is changed to match.

## 1. Where the pixel line is

design/G3.md S4 draws the proved/trusted line at the **span**. `desk` keeps that line and sharpens it:
ML computes, for each damaged scan line, runs of pixels; the framebuffer device applies them. The device
never decides which surface owns a pixel, never clips, never orders. It needs no font: `desk` defines
its own bitmap font in ML and text arrives at the device as spans like everything else, so "the shapes
of glyphs" leaves the trusted side.

The device's contract, the FFI oracle the theorems assume (`desk/hol/qdSpanScript.sml`, `apply_spans`):

    apply one span {y, x0, x1, paint, mode} to buffer fb:
      for x in [x0, x1): fb[y][x] := xfer mode (paint_at paint x y) fb[y][x]
    pixels outside [0,1024) x [0,768) are untouched; spans of one message apply in list order,
    atomically with respect to presentation (no frame shows half a message).

## 2. From `machine`: devices

```
type rgb = int                                   -- 0xRRGGBB
datatype paint = Solid of rgb
               | Pat of {bits : bytes, fg : rgb, bg : rgb}   -- 8 bytes, 8x8, anchored at screen (0,0):
                                                             -- bit (x mod 8) of byte (y mod 8), msb left
               | Run of bytes                                -- 3 bytes per pixel, x1 - x0 of them
datatype mode  = Copy | Or | Xor | Bic            -- QuickDraw's source modes on rgb, bitwise
               | Blend of int                     -- 0..255 coverage: dst + (src - dst) * a / 255 per channel
type span = {y : int, x0 : int, x1 : int, paint : paint, mode : mode}

interface Screen = {
  spans  : span list -> unit ;                    -- applied in order, then presented
  cursor : {bits : bytes, mask : bytes, hx : int, hy : int} -> unit latest ;   -- 16x16 1-bit + mask + hot spot;
                                                  -- the device draws the pointer itself, above the frame,
                                                  -- so motion costs no recomposition (a View, G3.md S6)
  query size : unit -> {w : int, h : int}         -- 1024, 768
}

type mods = {cmd : bool, opt : bool, shift : bool, ctrl : bool}
datatype input = Down of {x : int, y : int, button : int, mods : mods, t : int}
               | Up   of {x : int, y : int, button : int, mods : mods, t : int}
               | Move of {x : int, y : int, mods : mods, t : int}          -- coalesced: at most one per tick
               | Key  of {code : int, ch : int, mods : mods, repeat : bool, t : int}   -- ch: Unicode scalar or 0
               | KeyUp of {code : int, mods : mods, t : int}
               | Tick of {t : int}                -- 60 per second; t counts ticks since start
interface Input = { input : input -> unit }       -- the device tells the one holder it was given

interface Sound = {
  note    : {wave : int, hz : int, ms : int, vol : int} -> unit ;   -- wave 0 square 1 triangle 2 sine 3 noise;
                                                                    -- queued per voice, 4 voices
  samples : {rate : int, pcm : bytes} -> unit     -- signed 8-bit mono
}
```

Each input from a person carries the next undo colour (G3.md S5); `desk` does not need to see it.
The clock `Tick` is a Question (its answer is journalled); the screen and sound are Views.

`desk` needs nothing else from the framebuffer: no rectangles, no text, no scrolling primitive. If spans
at 1024x768 prove too slow through the message path, the fallback is one more verb of the same contract,
`blit : {x, y, w, h, pix : bytes}`, and `desk` will say so on the bus before using it.

## 3. From `res`: the language and how it runs today

1. **The route.** One command that starts the machine on the Mac with an image whose first vat is handed
   `{screen : ref Screen, sound : ref Sound, store : ref Store}` and receives `Input`. `desk` writes Res
   source files under `desk/res/` and they are installed at start. `desk` does not write an interpreter.
2. **Prims.** Scan conversion and compositing are pure total functions over integers and lists
   (`desk/hol/`: `region`, `qdShape`, `qdText`, `surf`). In tier 0 they are prims compiled with the image.
   Before the boxes are free, `desk` needs them to run *somehow*: either Res source interpreted (then the
   interpreter must manage about 2 million simple steps per frame of damage), or the same definitions
   written once in the ML that `res` executes. `desk` writes them in whatever `res` says runs.
3. **Language features used**: `int` with `div`, `mod`, bit and/or/xor and shifts; `bytes` with length,
   sub, concat, from-list; strings with `size`, `sub`, `^`, `Int.toString`; lists with the usual folds;
   records; datatypes; `ask`/`tell`/`new`/`spawn`/`restrict`; `delegate`; meta facets (`source`, `state`,
   `history`, `install`) for the inspector; a way to fork a vat and enact or drop (G3.md S5) for undo and
   try-it; `latest` delivery for motion and ticks.
4. **Toolbox interfaces `desk` publishes** (others program against these):

```
datatype pic = ...                                -- desk/hol/qdPictScript.sml; pictures are data
interface View    = { attach : ref Surface -> unit ; event : input -> unit ; resized : {w : int, h : int} -> unit }
interface Surface = { update : pic -> unit latest ; damage : (rect * pic) -> unit ;
                      make : {at : rect, clip : region option, view : ref View} -> ref Surface ;
                      place : rect -> unit ; raise : unit -> unit ; hide : bool -> unit ; rewire : ref View -> unit }
interface Wm      = { window : {title : str, at : rect, kind : wkind, doc : ref View, menus : menu list,
                                meta : (ref Meta) option} -> {content : ref Surface, win : ref Window} ;
                      alert : {icon : int, text : str, buttons : str list, on : ref Window option} -> int ;
                      clip  : unit -> ref Clipboard }
interface Window  = { title : str -> unit ; menus : menu list -> unit ; close : unit -> unit ;
                      dirty : bool -> unit ; proxy : clipping -> unit }
datatype menu = Menu of str * item list
datatype item = Item of {label : str, key : int, enabled : bool, mark : int, verb : str, arg : value}
              | Sub of str * item list | Sep
interface Clipboard = { put : clipping -> unit ; query get : unit -> clipping }
type clipping = {text : str option, pic : pic option, live : (ref Scriptable) option}
```

A menu item is a verb of the focused document's `Scriptable` interface (G3.md S3): the window manager
sends `verb(arg)` to `doc`. It decides nothing about what a command does.
