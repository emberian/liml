-- The compositor (mechanism only) and the clipboard.  The shell that holds the root surface is living.res.
-- Type-checked by the Res checker and running under the machine (desk/README.md).
--
-- All drawing is done by the library functions of desk/hol (prim f (...)): a picture is a list of
-- opcodes, and the compositor turns the table of surfaces into device spans with `prim frame`.
--
-- The language has no type abbreviations, so these are written out wherever they occur:
--   op    = str * int list * str list
--   pic   = op list
--   entry = int * int * int * int * int * pic * pic        -- id, parent, x, y, hidden, shape, picture

datatype ev = Down of (int * int * int * int * int * int)   -- seat, local x y, screen x y, modifiers
            | Up   of (int * int * int * int)               -- seat, screen x y, modifiers
            | Move of (int * int * int * int)               -- seat, screen x y, modifiers
            | Key  of (int * int * int * int)               -- seat, code, character, modifiers
            | Tick of int
            | Seat of (int * int * int)                     -- a pointer the device does not draw: seat, x, y
            | Boot of int                                   -- the machine started (again); 1 in a branch

interface View    = { attach : ref Surface -> unit ; event : ev -> unit ; resized : (int * int) -> unit ;
                      command : str -> unit ; active : int -> unit }
interface Surface = { update : (str * int list * str list) list -> unit latest ;
                      shape : (str * int list * str list) list -> unit ; place : (int * int) -> unit ;
                      hide : int -> unit ; front : unit -> unit ; rewire : ref View -> unit ;
                      make : (int * int * (str * int list * str list) list * ref View) -> ref Surface ;
                      keys_to : ref View -> unit ; ticks_to : ref View -> unit ; seats_to : ref View -> unit }
interface Comp    = { device : (int * int * str) -> unit ; flush : unit -> unit ; repaint : unit -> unit }
interface Installer = { install : (ref Meta * str) -> str list }
interface Clipboard = { put : (str * (str * int list * str list) list) -> unit ;
                        query get : unit -> (str * (str * int list * str list) list) }

fun min (a, b) = if a < b then a else b
fun max (a, b) = if a < b then b else a
fun size s = prim str_len (s)
fun substring (s, i, n) = prim substr (s, i, n)
fun flat l = List.concat l
fun nth l n = case l of [] => None | x :: r => if n = 0 then Some x else nth r (n - 1)
fun rect (w, h) = [("R", [0, 0, w, h], []), ("fill", [], [])]

-- ---------------------------------------------------------------------------------------------
-- The compositor.  It keeps the table of surfaces and the routes; it composes (prim frame: damage-
-- driven, desk/hol/qdSurf cstep), hit-tests (prim hit) and delivers.  It knows nothing of title bars
-- or dragging.  A surface is a facet of this object whose tag is the surface's number.
--
-- Several changes in one turn make one frame: a change marks the table dirty and the compositor
-- tells itself `flush`, which is delivered after the changes already on their way.
--
-- A press is held by the surface it landed on until the release (`grabs`, one per seat).  That is
-- state, so a capture taken between the two holds it; after a restart the machine says every button
-- is up (BOOT), and the next press of that seat ends the hold instead of starting another.

object compositor (screen : ref Port, w : int, h : int) : Comp + Surface = {
  state tbl   : (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list = []   -- top first among siblings
  state shown : (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list = []   -- what the device was last sent
  state route : (int * ref View) list = []
  state next  : int = 1
  state grabs : (int * int) list = []            -- seat, the surface that took its press
  state keys  : (ref View) option = None         -- the keyboard slot
  state ticks : (ref View) option = None
  state seats : (ref View) option = None         -- who draws the pointers of seats 1 to 3, and hears of a start
  state dirty : int = 0
  state frames : int = 0

  fun touch () = if dirty = 0 then (dirty := 1; tell self.flush ()) else ()
  fun change (id, f) =
    (tbl := List.map (fn e => case e of (i, p, x, y, hd, sh, pc) => if i = id then f e else e) tbl; touch ())
  fun deliver (id, e) = case find route id of Some v => tell v.event (e) | None => ()

  on flush () =
    if dirty = 1 then (tell screen.cmd (prim frame (w, h, 0, shown, tbl)); shown := tbl; dirty := 0; frames := frames + 1)
    else ()
  on repaint () = (tell screen.cmd (prim full (w, h, 0, tbl)); shown := tbl; dirty := 0; frames := frames + 1)

  on make (x, y, shp, v) via parent =
    let id = next in
    let s = restrict self to Surface tag id in
      (next := next + 1; tbl := (id, parent, x, y, 0, shp, []) :: tbl;
       route := (id, v) :: route; tell v.attach (s.it); touch (); s.it)
  on update pc via id = change (id, fn (i, p, x, y, hd, sh, old) => (i, p, x, y, hd, sh, pc))
  on shape sh via id  = change (id, fn (i, p, x, y, hd, old, pc) => (i, p, x, y, hd, sh, pc))
  on place (x, y) via id = change (id, fn (i, p, ox, oy, hd, sh, pc) => (i, p, x, y, hd, sh, pc))
  on hide b via id    = change (id, fn (i, p, x, y, hd, sh, pc) => (i, p, x, y, b, sh, pc))
  on front () via id  =
    (tbl := List.filter (fn (i, p, x, y, hd, sh, pc) => i = id) tbl @
            List.filter (fn (i, p, x, y, hd, sh, pc) => i <> id) tbl; touch ())
  on rewire v via id  = route := put route id v
  -- only the holder of the root surface (tag 0) binds the keyboard, the clock and the other seats
  on keys_to v via id  = if id = 0 then keys := Some v else ()
  on ticks_to v via id = if id = 0 then ticks := Some v else ()
  on seats_to v via id = if id = 0 then seats := Some v else ()

  on device (port, kind, bytes) =
    if port = 2 then
      (let (mods, x, y, code, ch) = prim ev (bytes) in
       let seat = mods div 64 in
       let g = (case find grabs seat of Some i => i | None => 0) in
         if kind = 1 then
           (if g <> 0 then (deliver (g, Up (seat, x, y, mods)); grabs := del grabs seat)
            else (let (id, lx, ly) = prim hit (tbl, x, y) in
                    if id < 0 then () else (grabs := put grabs seat id; deliver (id, Down (seat, lx, ly, x, y, mods)))))
         else if kind = 2 then
           (if g = 0 then () else (deliver (g, Up (seat, x, y, mods)); grabs := del grabs seat))
         else if kind = 3 then
           ((if seat > 0 then (case seats of Some v => tell v.event (Seat (seat, x, y)) | None => ()) else ());
            (if g = 0 then () else deliver (g, Move (seat, x, y, mods))))
         else if kind = 4 then (case keys of Some v => tell v.event (Key (seat, code, ch, mods)) | None => ())
         else ())
    else if port = 3 then (case ticks of Some v => tell v.event (Tick kind) | None => ())
    else if port = 0 andalso kind = 1 then
      -- the machine started: its screen is rebuilt by replay, and repainted whole for a vat born of a fork
      (tell screen.cmd (prim full (w, h, 0, tbl)); shown := tbl; dirty := 0; frames := frames + 1;
       (case seats of Some v => tell v.event (Boot (prim str_sub (bytes, 30))) | None => ()))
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
