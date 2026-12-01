-- The compositor (mechanism only) and the clipboard.  The shell that holds the root surface is living.res.  NOT YET RUN: -- design/LANGUAGE.md before the Res machine could execute it; see desk/README.md for what runs.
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
interface Meta    = { query source : unit -> str list ; query state : unit -> (str * str) list ;
                      query state_at : int -> (str * str) list ; query verbs : unit -> str list ;
                      query holds : unit -> (str * int) list ; query pending : unit -> str list ;
                      query history : unit -> int ; query record : int -> str ;
                      query proved : unit -> (str * int) list ; cut : int -> unit }
interface Ctl     = { mark : str -> unit ; restore : str -> unit ; fork : unit -> unit ; keep : int -> unit ;
                      query held : unit -> str list ; query released : unit -> int }
interface Opener  = { back : (ref Surface * ref Meta * int * int * str * str * int) -> unit ; cut : (ref Meta * int) -> unit }
interface Wm      = { window : (str * str * int * int * int * int * ref View * ref Meta) -> ref Surface ;
                      status : str -> unit ; close : unit -> unit ; moment : str -> unit ;
                      opener : ref Opener -> unit }
interface Clipboard = { put : (str * (str * int list * str list) list) -> unit ; query get : unit -> (str * (str * int list * str list) list) }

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

