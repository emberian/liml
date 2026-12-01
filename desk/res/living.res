-- The shell: the interface made of the machine's own nature.  PARSES (desk/res/check.sh); NOT YET RUN.
--
-- There is no menu bar and no application.  A surface has a FRONT (what its resident draws) and a BACK
-- (the resident itself: state, verbs, code, wires, strands, what is proved of it), and its journal runs
-- along its bottom edge on both sides.  Pressing the folded corner turns it over where it stands.  The
-- shell, the compositor, the clipboard, the gate and the opener are surfaces like any other: each handed
-- the shell its own Meta facet when it asked for a window, and that facet is the only power the opener
-- has over it.  Moments are objects on the desktop; a fork is two desktops; the gate shows what waits.
--
-- What this needs from the language machine is the Meta and Ctl interfaces of toolbox.res; where the
-- machine does not yet answer them, the back of a surface is empty, not invented.

fun wrec (x, nx, ny, nw, nh, nback, nat, nstat) =
  {id = x.id, frame = x.frame, content = x.content, doc = x.doc, meta = x.meta, x = nx, y = ny, w = nw, h = nh,
   title = x.title, who = x.who, back = nback, at = nat, status = nstat}

-- The opener draws the back of a surface.  It is a resident with a window, so it has a back too, and
-- pressing its own corner sends it its own Meta: it opens itself with the code that is then on screen.
object opener () : View + Opener = {
  state surf : (ref Surface) option = None
  state last : str = ""
  state n    : int = 0
  fun show () = case surf of None => ()
    | Some s => s ! update ([("ink", [16447462], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [2236962], []),
                            ("text", [8, 8], ["turned over so far: " ^ Int.toString n]),
                            ("text", [8, 24], ["last: " ^ last])])
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = ()
  on command v = ()
  on event e = ()
  -- draw the back of (frame, meta) at journal position `at`; at < 0 means now
  on back (frame, m, w, h, title, who, at) =
    let nj = ask m.history () in
    let k = if at < 0 then nj - 1 else at in
    let st = if at < 0 then ask m.state () else ask m.state_at (k) in
      (frame ! update (prim look_open (w, h, title, who, st, ask m.verbs (), ask m.source (),
                                       ask m.holds (), ask m.pending (), ask m.proved (), nj, k,
                                       ask m.record (k)));
       last := title; n := n + 1; show ())
  -- pulling a wire off: the k-th reference the resident holds is revoked, for good
  on cut (m, k) = m ! cut (k)
}

-- The gate: what this desktop has said to the world and the world has not yet been told.
object gate (ctl : ref Ctl) : View = {
  state surf : (ref Surface) option = None
  fun show () = case surf of None => ()
    | Some s => let h = ask ctl.held () in
        s ! update (prim look_gate (1024, h, ask ctl.released (), (case h of [] => 0 | _ => 1)))
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = show ()
  on command v = show ()
  on event e = case e of Tick n => show () | _ => ()
}

object shell (root : ref Surface, sound : ref Port, ctl : ref Ctl, w : int, h : int) : View + Wm = {
  state wins  : { id : int, frame : ref Surface, content : ref Surface, doc : ref View, meta : ref Meta,
                  x : int, y : int, w : int, h : int, title : str, who : str, back : int, at : int,
                  status : str } list = []                       -- front first
  state next  : int = 1
  state trunk : (ref Surface) option = None
  state desk  : (ref Surface) option = None
  state open  : (ref Opener) option = None                       -- the opener, once it has a window
  state moments : str list = []
  state turns : int = 0                                          -- inputs this shell has routed
  state act   : int = 0
  state awin  : int = 0
  state ax    : int = 0
  state ay    : int = 0
  state forked : int = 0

  fun click (hz) = sound ! cmd (prim note (0, 0, hz, 30, 60))
  fun get id = case filter (fn x => x.id = id) wins of x :: r => Some x | [] => None
  fun set (id, f) = wins := map (fn x => if x.id = id then f x else x) wins
  fun front () = case wins of [] => 0 | x :: r => x.id
  fun draw (x) =
    if x.back = 1 then
      (case open of Some o => o ! back (x.frame, x.meta, x.w, x.h, x.title, x.who, x.at) | None => ())
    else
      let nj = ask x.meta.history () in
        x.frame ! update (prim look_surface (x.w, x.h, (if x.id = front () then 1 else 0), x.title, x.who,
                                             count (ask x.meta.holds ()), count (ask x.meta.pending ()),
                                             nj, (if x.at < 0 then nj - 1 else x.at)))
  fun count l = case l of [] => 0 | a :: r => 1 + count r
  fun draw_all () = (map (fn x => draw (x)) wins; ())
  fun draw_trunk () = case trunk of None => ()
    | Some t => t ! update (prim look_trunk (w, [("ember", 2236962)], turns, turns - 1, ""))
  fun mom (ms, k) = case ms of [] => []
    | m :: r => append (prim look_moment (w - 54, 60 + 90 * k, 0, m, "alive")) (mom (r, k + 1))
  fun draw_desk () = case desk of None => ()
    | Some d => d ! update (append (prim look_desk (w, h)) (mom (moments, 0)))
  fun activate id = case get id of None => ()
    | Some x => (wins := x :: filter (fn y => y.id <> id) wins; x.frame ! front ();
                 root ! keys_to ((restrict self to View tag 0).it); draw_all ())
  fun lay (x) =
    (x.frame ! place (x.x, x.y); x.frame ! shape (prim surface_shape (x.w, x.h));
     x.content ! shape (rect (x.w - 2, x.h - 33)); x.content ! hide (x.back);
     x.doc ! resized (x.w - 2, x.h - 33); draw (x))

  on attach s = (desk := Some s; draw_desk ())
  on resized p = ()
  on active a = ()
  on command v = ()

  on window (title, who, x, y, ww, hh, doc, m) =
    let id = next in
    let f = ask root.make (x, y, prim surface_shape (ww, hh), (restrict self to View tag id).it) in
    let c = ask f.make (1, 20, rect (ww - 2, hh - 33), (restrict self to View tag (id + 100000)).it) in
      (next := next + 1;
       wins := {id = id, frame = f, content = c, doc = doc, meta = m, x = x, y = y, w = ww, h = hh,
                title = title, who = who, back = 0, at = 0 - 1, status = ""} :: wins;
       doc ! attach ((restrict c to Surface tag id).it); activate id; c)
  on opener o = open := Some o
  on status s via id = set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, x.at, s))
  on close () via id =
    (case get id of Some x => x.frame ! hide (1) | None => (); wins := filter (fn y => y.id <> id) wins; draw_all ())
  -- a moment: the control facet names a cut of everything; the name becomes an object on the desktop
  on moment name = (ctl ! mark (name); moments := append moments [name]; click 990; draw_desk ())

  on event e via id =
    (turns := turns + 1; draw_trunk ();
     case e of
       Tick n => ()
     | Key (code, ch, mods) =>
         if prim band (mods, 8) <> 0 andalso ch = 109 then (ctl ! mark ("moment " ^ Int.toString turns);
                                                           moments := append moments ["moment " ^ Int.toString turns]; draw_desk ())
         else if prim band (mods, 8) <> 0 andalso ch = 102 then (forked := 1; ctl ! fork ())
         else if prim band (mods, 8) <> 0 andalso (ch = 49 orelse ch = 50) then (forked := 0; ctl ! keep (ch - 49))
         else (case get (front ()) of Some x => x.doc ! event (e) | None => ())
     | Down (lx, ly, gx, gy, mods) =>
         if id = 0 then                                           -- the desktop: a moment under the pointer comes alive
           (if gx > w - 60 andalso gy > 60 then
              (case nth moments ((gy - 60) div 90) of Some m => (click 660; ctl ! restore (m)) | None => ())
            else ())
         else if id >= 100000 then
           (activate (id - 100000); case get (id - 100000) of Some x => x.doc ! event (e) | None => ())
         else
           (activate id;
            case get id of None => ()
            | Some x =>
                let part = prim surface_part (x.w, x.h, lx, ly) in
                  (act := part; awin := id; ax := gx - x.x; ay := gy - x.y;
                   if part = 2 then                               -- the corner: turn it over, in place
                     (click 520; set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1 - x.back, x.at, x.status));
                      case get id of Some y => lay (y) | None => ())
                   else if part = 5 then                          -- the strip: be as you were then
                     (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1, prim strip_at (lx), x.status));
                      case get id of Some y => lay (y) | None => ())
                   else if part = 7 then (ax := x.w - gx; ay := x.h - gy)
                   else ()))
     | Move (gx, gy, mods) =>
         if act = 1 then
           (set (awin, fn x => wrec (x, gx - ax, (if gy - ay < 21 then 21 else gy - ay), x.w, x.h, x.back, x.at, x.status));
            case get awin of Some x => x.frame ! place (x.x, x.y) | None => ())
         else if act = 5 then
           (set (awin, fn x => wrec (x, x.x, x.y, x.w, x.h, 1, prim strip_at (gx - x.x), x.status));
            case get awin of Some x => draw (x) | None => ())
         else if act = 7 then
           (set (awin, fn x => wrec (x, x.x, x.y, (if gx + ax < 160 then 160 else gx + ax),
                                    (if gy + ay < 90 then 90 else gy + ay), x.back, x.at, x.status));
            case get awin of Some x => lay (x) | None => ())
         else (case get (id - 100000) of Some x => x.doc ! event (e) | None => ())
     | Up (gx, gy, mods) =>
         let a = act in
           (act := 0;
            if a = 5 then                                         -- letting go of the strip: back to now
              (set (awin, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, 0 - 1, x.status));
               case get awin of Some x => draw (x) | None => ())
            else if a = 6 orelse a = 0 then
              (case get (id - 100000) of Some x => x.doc ! event (e) | None => ())
            else ()))
}
