-- The toolbox of the fantasy G3: the compositor (mechanism only), the window manager and the menu bar
-- (policy, an ordinary resident that can be replaced), the clipboard.  NOT YET RUN: -- design/LANGUAGE.md before the Res machine could execute it; see desk/README.md for what runs.
--
-- All drawing is done by the library functions of desk/hol (prim f (...)): a picture is a list of
-- opcodes, and the compositor turns the table of surfaces into device spans with `prim frame`.

-- op    = str * int list * str list
-- pic   = op list
-- entry = int * int * int * int * int * (str * int list * str list) list * pic        -- id, parent, x, y, hidden, shape, picture
-- item  = str * int * int                                -- label, command key, flags (1 dim 2 check 4 sub)

datatype ev = Down of (int * int * int * int * int)         -- local x y, screen x y, modifiers
            | Up   of (int * int * int)                     -- screen x y, modifiers
            | Move of (int * int * int)
            | Key  of (int * int * int)                     -- code, character, modifiers
            | Tick of int

datatype menu = Menu of (str * (str * int * int * str) list)   -- title; label, key, flags, verb

interface Port    = { cmd : str -> unit }
interface Input   = { device : (int * int * str) -> unit }
interface View    = { attach : ref Surface -> unit ; event : ev -> unit ; resized : (int * int) -> unit ;
                      command : str -> unit ; active : int -> unit }
interface Surface = { update : (str * int list * str list) list -> unit latest ; shape : (str * int list * str list) list -> unit ; place : (int * int) -> unit ;
                      hide : int -> unit ; front : unit -> unit ; rewire : ref View -> unit ;
                      make : (int * int * (str * int list * str list) list * ref View) -> ref Surface ;
                      keys_to : ref View -> unit ; ticks_to : ref View -> unit }
interface Wm      = { window : (str * int * int * int * int * int * ref View * menu list) -> ref Surface ;
                      status : str -> unit ; menus : menu list -> unit ; close : unit -> unit ;
                      alert : (str * str list) -> int }
interface Clipboard = { put : (str * (str * int list * str list) list) -> unit ; query get : unit -> (str * (str * int list * str list) list) }

-- records have no update form: these rebuild a window record
fun geo (x, nx, ny, nw, nh, nk) =
  {id = x.id, frame = x.frame, content = x.content, doc = x.doc, x = nx, y = ny, w = nw, h = nh, kind = nk,
   title = x.title, status = x.status, menus = x.menus, zx = x.zx, zy = x.zy, zw = x.zw, zh = x.zh}
fun zoomed (x, nx, ny, nw, nh) =
  {id = x.id, frame = x.frame, content = x.content, doc = x.doc, x = nx, y = ny, w = nw, h = nh, kind = x.kind,
   title = x.title, status = x.status, menus = x.menus, zx = x.x, zy = x.y, zw = x.w, zh = x.h}
fun told (x, st, ms) =
  {id = x.id, frame = x.frame, content = x.content, doc = x.doc, x = x.x, y = x.y, w = x.w, h = x.h, kind = x.kind,
   title = x.title, status = st, menus = ms, zx = x.zx, zy = x.zy, zw = x.zw, zh = x.zh}

fun map f l = case l of [] => [] | x :: r => f x :: map f r
fun filter p l = case l of [] => [] | x :: r => if p x then x :: filter p r else filter p r
fun append a b = case a of [] => b | x :: r => x :: append r b
fun find k l = case l of [] => None | (j, v) :: r => if j = k then Some v else find k r
fun del k l = filter (fn (j, v) => j <> k) l
fun flat l = case l of [] => [] | x :: r => append x (flat r)
fun nth l n = case l of [] => None | x :: r => if n = 0 then Some x else nth r (n - 1)
fun band (a, b) = prim band (a, b)
fun rect (w, h) = [("R", [0, 0, w, h], []), ("fill", [], [])]

-- ---------------------------------------------------------------------------------------------
-- The compositor.  It keeps the table of surfaces and the routes; it composes (prim frame: damage-
-- driven, desk/hol/qdSurf cstep), hit-tests (prim hit) and delivers.  It knows nothing of title bars,
-- menus or dragging.  A surface is a facet of this object whose tag is the surface's number.

object compositor (screen : ref Port, w : int, h : int) : Input + Surface = {
  state tbl   : (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list = []                  -- top first among siblings
  state shown : (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list = []                  -- what the device was last sent
  state route : (int * ref View) list = []
  state next  : int = 1
  state grab  : int = 0                          -- the surface that took the press
  state keys  : (ref View) option = None         -- the keyboard slot
  state ticks : (ref View) option = None

  fun reframe () = (screen ! cmd (prim frame (w, h, 0, shown, tbl)); shown := tbl)
  fun change (id, f) = tbl := map (fn e => case e of (i, p, x, y, hd, sh, pc) => if i = id then f e else e) tbl
  fun deliver (id, e) = case find id route of Some v => v ! event (e) | None => ()

  on make (x, y, shp, v) via parent =
    let id = next in
    let s = restrict self to Surface tag id in
      (next := next + 1; tbl := (id, parent, x, y, 0, shp, []) :: tbl;
       route := (id, v) :: route; v ! attach (s.it); s.it)
  on update pc via id = (change (id, fn (i, p, x, y, hd, sh, old) => (i, p, x, y, hd, sh, pc)); reframe ())
  on shape sh via id  = (change (id, fn (i, p, x, y, hd, old, pc) => (i, p, x, y, hd, sh, pc)); reframe ())
  on place (x, y) via id = (change (id, fn (i, p, ox, oy, hd, sh, pc) => (i, p, x, y, hd, sh, pc)); reframe ())
  on hide b via id    = (change (id, fn (i, p, x, y, hd, sh, pc) => (i, p, x, y, b, sh, pc)); reframe ())
  on front () via id  =
    (tbl := append (filter (fn (i, p, x, y, hd, sh, pc) => i = id) tbl)
                   (filter (fn (i, p, x, y, hd, sh, pc) => i <> id) tbl); reframe ())
  on rewire v via id  = route := (id, v) :: del id route
  -- only the holder of the root surface (tag 0) binds the keyboard and the clock
  on keys_to v via id  = if id = 0 then keys := Some v else ()
  on ticks_to v via id = if id = 0 then ticks := Some v else ()

  on device (port, kind, bytes) =
    if port = 2 then
      let (k, mods, x, y, code, ch) = prim ev (bytes) in
        if k = 1 then
          let (id, lx, ly) = prim hit (tbl, x, y) in
            if id < 0 then () else (grab := id; deliver (id, Down (lx, ly, x, y, mods)))
        else if k = 2 then (if grab = 0 then () else (deliver (grab, Up (x, y, mods)); grab := 0))
        else if k = 3 then (if grab = 0 then () else deliver (grab, Move (x, y, mods)))
        else if k = 4 then (case keys of Some v => v ! event (Key (code, ch, mods)) | None => ())
        else ()
    else if port = 3 then (case ticks of Some v => v ! event (Tick kind) | None => ())
    else ()
}

-- ---------------------------------------------------------------------------------------------
-- The clipboard: one clipping, as text and as a picture.

object clipboard () : Clipboard = {
  state text : str = ""
  state pict : (str * int list * str list) list = []
  on put (t, p) = (text := t; pict := p)
  on get () = (text, pict)
}

-- ---------------------------------------------------------------------------------------------
-- The window manager.  It holds the root surface.  Each window is a frame surface it draws (prim
-- look_win) with a content surface inside; the document is given the content surface to draw on, and
-- its events pass through here, which is where the author key is: with option held a press is sent to
-- the inspector and never to the document.
--
-- Departures from the 1997 guidelines, on purpose: a window drags and resizes live, not as an outline;
-- every window has a status line that tells what is saved; an alert belongs to one window and blocks
-- nothing else (the strand that asked waits, the machine does not); there is no application menu
-- because there are no applications to switch between, only documents.


object wm (root : ref Surface, sound : ref Port, w : int, h : int, inspector : (ref View) option)
    : View + Wm = {
  state wins  : { id : int, frame : ref Surface, content : ref Surface, doc : ref View, x : int, y : int, w : int, h : int, kind : int, title : str, status : str, menus : menu list, zx : int, zy : int, zw : int, zh : int } list = []                   -- front first
  state next  : int = 1
  state bar   : (ref Surface) option = None
  state drop  : (ref Surface) option = None     -- the open pull-down menu
  state open  : int = 0 - 1                     -- which title is open
  state hi    : int = 0 - 1                     -- highlighted item
  state act   : int = 0                         -- what a press started: 1 drag 2 close 3 zoom 4 collapse 5 grow 9 menu
  state awin  : int = 0
  state ax    : int = 0
  state ay    : int = 0
  state clock : str = ""
  state desk  : (ref Surface) option = None

  fun click (hz) = sound ! cmd (prim note (0, 0, hz, 30, 60))
  fun front () = case wins of [] => None | x :: r => Some x
  fun sys_menu () = Menu (prim mark (), [("About This Machine", 0, 0, "about"), ("", 0, 0, ""),
                                         ("Undo", 90, 0, "undo"), ("Try It First", 84, 0, "try"),
                                         ("Keep This Future", 75, 0, "keep"), ("Drop It", 0, 0, "drop")])
  fun menus () = sys_menu () :: (case front () of Some x => x.menus | None => [])
  fun titles () = map (fn Menu (t, its) => t) (menus ())
  fun items k = case nth (menus ()) k of
                  Some (Menu (t, its)) => map (fn (l, key, fl, v) => (l, key, fl)) its | None => []
  fun verb (k, i) = case nth (menus ()) k of
                  Some (Menu (t, its)) => (case nth its i of Some (l, key, fl, v) => v | None => "")
                | None => ""
  fun draw_bar () = case bar of Some b => b ! update (prim look_menubar (w, titles (), open, clock)) | None => ()
  fun draw_win (x, active) =
    x.frame ! update (prim look_win (x.w, x.h, active, x.kind, 0, x.title, x.status))
  fun draw_all () = case wins of [] => ()
    | x :: r => (draw_win (x, 1); map (fn y => draw_win (y, 0)) r; ())
  fun set (id, f) = wins := map (fn x => if x.id = id then f x else x) wins
  fun get id = case filter (fn x => x.id = id) wins of x :: r => Some x | [] => None
  fun activate id =
    case get id of None => ()
    | Some x =>
        ((case front () of Some old => if old.id = id then () else old.doc ! active (0) | None => ());
         wins := x :: filter (fn y => y.id <> id) wins;
         x.frame ! front (); x.doc ! active (1); root ! keys_to ((restrict self to View tag 0).it);
         draw_all (); draw_bar ())
  fun place (x) = (x.frame ! place (x.x, x.y))
  fun resize (x) =
    (x.frame ! shape (prim win_shape (x.w, x.h, x.kind)); draw_win (x, 1);
     x.content ! shape (rect (x.w - 2, x.h - 37)); x.content ! hide (if x.kind = 2 then 1 else 0);
     x.doc ! resized (x.w - 2, x.h - 37))
  fun close_menu () =
    ((case drop of Some d => d ! hide (1) | None => ()); drop := None; open := 0 - 1; hi := 0 - 1; draw_bar ())
  fun open_menu k =
    (close_menu (); open := k;
     let d = ask root.make (prim bar_x (titles (), k), 20, prim menu_shape (items k), (restrict self to View tag (0 - 2)).it) in
       (d ! update (prim look_menu (items k, 0 - 1)); drop := Some d; draw_bar ()))
  fun command v =
    if v = "" then ()
    else if v = "about" then () -- the About box is a document like any other: desk.res opens it
    else (click 880; case front () of Some x => x.doc ! command (v) | None => ())

  on attach s = ()
  on resized p = ()
  on active a = ()
  on command v = command v

  on window (title, x, y, ww, hh, kind, doc, ms) =
    let id = next in
    let me = restrict self to View tag id in
    let f = ask root.make (x, y, prim win_shape (ww, hh, kind), me.it) in
    let c = ask f.make (1, 20, rect (ww - 2, hh - 37), (restrict self to View tag (id + 100000)).it) in
      (next := next + 1;
       wins := {id = id, frame = f, content = c, doc = doc, x = x, y = y, w = ww, h = hh, kind = kind,
                title = title, status = "", menus = ms, zx = x, zy = y, zw = ww, zh = hh} :: wins;
       doc ! attach ((restrict c to Surface tag id).it);      -- the document may draw; it cannot move or raise
       activate id; c)

  on status s via id = (set (id, fn x => told (x, s, x.menus)); case get id of Some x => draw_win (x, 1) | None => ())
  on menus ms via id = (set (id, fn x => told (x, x.status, ms)); draw_bar ())
  on close () via id =
    (case get id of Some x => (x.frame ! hide (1); wins := filter (fn y => y.id <> id) wins) | None => ();
     case front () of Some y => activate y.id | None => draw_bar ())

  -- an alert is a small window of its own; the asker's strand waits for the button, nothing else does
  on alert (text, buttons) = 0

  on event e via id =
    case e of
      Tick n => ()
    | Key (code, ch, mods) =>
        if band (mods, 8) <> 0 then                      -- a command key: find it in the menus
          let hits = filter (fn (l, key, fl, v) => key = ch orelse key = ch - 32)
                       (flat (map (fn Menu (t, its) => its) (menus ()))) in
            (case hits of (l, key, fl, v) :: r => command v | [] => click 220)
        else (case front () of Some x => x.doc ! event (e) | None => ())
    | Down (lx, ly, gx, gy, mods) =>
        if id = 0 - 1 then                               -- the menu bar
          let k = prim bar_hit (titles (), gx) in
            if k < 0 then close_menu () else (act := 9; open_menu k)
        else if id = 0 - 2 then act := 9
        else if id >= 100000 then                        -- a content surface
          (activate (id - 100000);
           case get (id - 100000) of None => ()
           | Some x =>
               if band (mods, 4) <> 0 then               -- the author key
                 (case inspector of Some i => i ! event (Down (lx, ly, id - 100000, 0, mods)) | None => ())
               else x.doc ! event (e))
        else
          (activate id;
           case get id of None => ()
           | Some x =>
               let part = prim win_part (x.w, x.h, x.kind, lx, ly) in
                 (act := part; awin := id; ax := gx - x.x; ay := gy - x.y;
                  if part = 5 then (ax := x.w - gx; ay := x.h - gy) else ()))
    | Move (gx, gy, mods) =>
        if act = 9 then
          (if gy < 20 then
             let k = prim bar_hit (titles (), gx) in
               if k >= 0 andalso k <> open then open_menu k else ()
           else
             let i = prim menu_hit (items open, gy - 20) in
               if i = hi then () else
                 (hi := i; case drop of Some d => d ! update (prim look_menu (items open, i)) | None => ()))
        else if act = 1 then
          (set (awin, fn x => geo (x, gx - ax, if gy - ay < 21 then 21 else gy - ay, x.w, x.h, x.kind));
           case get awin of Some x => place x | None => ())
        else if act = 5 then
          (set (awin, fn x => geo (x, x.x, x.y, if gx + ax < 120 then 120 else gx + ax,
                                  if gy + ay < 80 then 80 else gy + ay, x.kind));
           case get awin of Some x => resize x | None => ())
        else (case get (id - 100000) of Some x => x.doc ! event (e) | None => ())
    | Up (gx, gy, mods) =>
        let a = act in
          (act := 0;
           if a = 9 then (let k = open in let i = hi in (close_menu (); if i >= 0 then command (verb (k, i)) else ()))
           else if a = 2 then (click 440; case get awin of Some x => x.doc ! command ("close") | None => ())
           else if a = 3 then
             (click 660;
              set (awin, fn x => if x.w = w andalso x.h = h - 21
                                 then geo (x, x.zx, x.zy, x.zw, x.zh, x.kind)
                                 else zoomed (x, 0, 21, w, h - 21));
              case get awin of Some x => (place x; resize x) | None => ())
           else if a = 4 then
             (click 330; set (awin, fn x => geo (x, x.x, x.y, x.w, x.h, if x.kind = 2 then 0 else 2));
              case get awin of Some x => resize x | None => ())
           else if a = 1 orelse a = 5 then ()
           else (case get (id - 100000) of Some x => x.doc ! event (e) | None => ()))
}
