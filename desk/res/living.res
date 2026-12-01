-- The shell: the interface made of the machine's own nature.  Type-checked and running (desk/README.md).
--
-- There is no menu bar and no application.  A surface has a FRONT (what its resident draws) and a BACK
-- (the resident itself: state, verbs, code, wires, strands, what is proved of it), and the journal of
-- its vat runs along its bottom edge on both sides.  Pressing the folded corner turns it over where it
-- stands.  The shell, the compositor, the gate and the opener are surfaces like any other: each handed
-- the shell its own Meta facet when it asked for a window, and that facet is the only power the opener
-- has over it.
--
-- Everything a back shows is asked of the kernel when it is drawn: Meta.state, Meta.source,
-- Meta.pending, Ctl.objects, Ctl.facets, Ctl.history, Ctl.record, and the theorem table of the image
-- (prim theorems).  Nothing on a back is written here except the names of the theorems that speak of
-- each class (`about`, a field of the opener, which its own back shows).

interface Opener = { back : (ref Surface * ref Meta * ref Ctl * int * int * str * str * int * int) -> unit ;
                     query pick : (ref Meta * int * int * int * int) -> (int * int) ;
                     edit : (ref Meta * int * str) -> unit ; shell : ref Wm -> unit }
interface Wm     = { window : (str * str * int * int * int * int * ref View * ref Meta * ref Ctl) -> ref Surface ;
                     opener : ref Opener -> unit ; gate : ref View -> unit ;
                     chose : (int * int) -> unit ; redraw : unit -> unit }

-- how many ticks a strip of this width shows for a journal of nj records, and where record k falls
fun strip_n (w, nj) = min (nj, (w - 14) div 6)
fun strip_k (w, nj, k) = if nj <= 0 then 0 else (k * strip_n (w, nj)) div nj
fun strip_rec (w, nj, t) = let n = strip_n (w, nj) in if n <= 0 then 0 else min ((max (t, 0) * nj) div n, nj - 1)

fun take (l, n) = case l of [] => [] | x :: r => if n <= 0 then [] else x :: take (r, n - 1)
fun ons src = case src of [] => []
  | a :: r => let t = prim print_ast (a) in if prim starts (t, "on ") = 1 then t :: ons r else ons r

-- The opener draws the back of a surface.  It is a resident with a window, so it has a back too, and
-- pressing its own corner sends it its own Meta: it opens itself with the code that is then on screen.
-- rows a back of height h has under its headings
fun back_rows h = (h - 75) div 13

object opener (ctl : ref Ctl, clip : ref Clipboard) : View + Opener + Installer = {
  state wm   : (ref Wm) option = None
  state pads : int = 0
  state surf : (ref Surface) option = None
  state last : str = ""
  state n    : int = 0
  -- the theorems that speak of the residents of each class; "*" of every resident
  state about : (str * str list) list =
    [("compositor", ["compose_painter", "cstep_frame", "hit_inverse", "press_exact"]),
     ("note", ["char_at_caret", "wrap_flat"]),
     ("gate", ["rturn_holds_world", "enact_releases_in_order"]),
     ("opener", ["only_connectivity", "revoke_final"]),
     ("shell", ["fork_is_the_past", "fork_is_silent", "hist_is_journal"]),
     ("*", ["res_safe", "upgrade_owed_exact"])]

  fun show () = case surf of    | Some s => tell s.update ([("ink", [16447462], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [2236962], []),
                                ("text", [8, 8], ["turned over so far: " ^ Int.toString n]),
                                ("text", [8, 24], ["last: " ^ last])])
  fun status name = case find (prim theorems ()) name of Some s => s | None => ""
  fun proofs cls =
    List.map (fn name => (name, status name))
             ((case find about cls of Some l => l | None => []) @ (case find about "*" of Some l => l | None => []))
  fun wires (mine, fcs, st) =
      List.concat (List.map (fn (k, v) =>
        List.map (fn (vat, f, ifc) =>
                    (k ^ "  " ^ ifc ^ " " ^ vat ^ "#" ^ Int.toString f,
                     (if vat = mine then
                        (case List.filter (fn fc => fc.id = f) fcs of fc :: r => (if fc.live then 1 else 0) | [] => 0)
                      else 1)))
                 (prim refs (v))) st)

  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = ()
  on command v = ()
  on event e = ()

  -- draw the back of the resident behind m on its frame; `at` is a record of its vat's journal, or
  -- -1 for now; `sel` is which of its handlers the code column shows
  on back (frame, m, c, w, h, title, who, at, sel) =
    let nj = ask c.history () in
    let k = if at < 0 then nj - 1 else min (at, nj - 1) in
    let st = ask m.state () in
    let src = ask m.source () in
    let cls = (case List.filter (fn o => o.meta = m) (ask c.objects ()) of o :: r => o.class | [] => "") in
    let hs = ons src in
    let cw = (w div 3 - 14) div 6 in
    let rows = back_rows h in
    let code = (case nth hs sel of Some t => prim wrap (0, w div 3 - 18, t) | None => []) in
    let pend = ask m.pending () in
      (tell frame.update (prim look_open (w, h, title, who,
          take (List.map (fn (name, v) => (name, prim clip (prim show (v), cw - 8))) st, rows div 2),
          take (List.map (fn t => prim clip (prim upto (substring (t, 3, size t - 3), " ="), cw)) hs, rows - min (List.length st, rows div 2) - 2),
          take (code, rows),
          take (wires ((case prim ref_parts (c) of (v, f, i) => v), ask c.facets (), st), 6),
          List.map (fn p => p.handler ^ "#" ^ Int.toString p.label ^ "  " ^ p.kind ^ " " ^ p.detail) pend,
          proofs cls, strip_n (w, nj), strip_k (w, nj, k),
          "record " ^ Int.toString k ^ "   " ^ prim rec_text (ask c.record (k)) ^
            (if at < 0 then "" else "   (the state shown is now)")));
       last := title; n := n + 1; show ())

  on shell s = wm := Some s

  -- what is under (lx, ly) on a back: (1, k) the k-th verb, (2, k) the k-th wire, (3, 0) the code
  on pick (m, w, h, lx, ly) =
    let ns = min (List.length (ask m.state ()), back_rows h div 2) in
      if ly < 41 orelse ly >= h - 30 then (0, 0)
      else if lx < w div 3 then (if ly >= 64 + 13 * ns then (1, (ly - 64 - 13 * ns) div 13) else (0, 0))
      else if lx < (2 * w) div 3 then (3, 0)
      else (2, (ly - 41) div 13)

  -- the code of a handler, in a note that can install what it holds into the resident it came from
  on edit (m, sel, title) =
    (case (nth (ons (ask m.source ())) sel, wm) of
       (Some t, Some w) =>
         (let ed = new note (clip, t, Some ((restrict self to Installer tag 0).it), Some m) in
            (pads := pads + 1;
             ask w.window ("code of " ^ title, "note", 300 + 24 * pads, 280 + 24 * pads, 420, 200, ed.it, ed.meta, ctl); ()))
     | x => ())

  -- text into a running resident: parsed, checked against what the resident is and what its
  -- waiting strands are owed, and installed; or the reasons it was refused
  on install (m, text) =
    (case prim parse (text) of
       Err e => ["syntax: " ^ e]
     | Ok items =>
         (case ask m.install (items) of
            Ok u => ((case wm of Some w => tell w.redraw () | None => ()); [])
          | Err es => es))
}

-- The gate: what this desktop has said to the world and the world has not yet been told.
object gate (ctl : ref Ctl, w : int) : View = {
  state surf : (ref Surface) option = None
  state released : int = 0
  fun show () = case surf of None => ()
    | Some s => let hd = ask ctl.held () in
        tell s.update (prim look_gate (w, List.map (fn b => Int.toString (size b) ^ " bytes") hd, released,
                                       (case hd of [] => 0 | x :: r => 1)))
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = show ()
  on command v = show ()
  on event e = ()
}

-- The front of a resident that draws nothing of its own (the shell, the compositor): its state, read
-- through its Meta facet each time it is shown.
object face (m : ref Meta, lines : int) : View = {
  state surf : (ref Surface) option = None
  fun rows (st, k) = case st of [] => []
    | (name, v) :: r => if k >= lines then [] else
        ("text", [8, 6 + 13 * k], [name ^ " = " ^ prim clip (prim show (v), 40)]) :: rows (r, k + 1)
  fun show () = case surf of None => ()
    | Some s => tell s.update ([("ink", [16777215], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [2236962], [])] @
                               rows (ask m.state (), 0))
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = show ()
  on command v = show ()
  on event e = (case e of Down p => show () | x => ())
}

object shell (root : ref Surface, sound : ref Port, ctl : ref Ctl, w : int, h : int) : View + Wm = {
  state wins  : { id : int, frame : ref Surface, content : ref Surface, doc : ref View, meta : ref Meta,
                  ctl : ref Ctl, x : int, y : int, w : int, h : int, title : str, who : str, back : int,
                  at : int, sel : int } list = []                -- front first
  state next  : int = 1
  state trunk : (ref Surface) option = None
  state desk  : (ref Surface) option = None
  state open  : (ref Opener) option = None                       -- the opener, once it has a window
  state gatev : (ref View) option = None
  state moments : (str * int) list = []                          -- a name, and how many records it is
  state turns : int = 0                                          -- inputs this shell has routed
  state act   : int = 0
  state awin  : int = 0
  state ax    : int = 0
  state ay    : int = 0
  state seats : (int * ref Surface) list = []                    -- the pointers of seats 1 to 3
  state here  : int list = [0]                                   -- the seats that have been heard from

  fun click (hz) = tell sound.cmd (prim note (0, 0, hz, 30, 60))
  fun get id = case List.filter (fn x => x.id = id) wins of x :: r => Some x | [] => None
  fun wrec (x, nx, ny, nw, nh, nback, nat, nsel) =
    {id = x.id, frame = x.frame, content = x.content, doc = x.doc, meta = x.meta, ctl = x.ctl,
     x = nx, y = ny, w = nw, h = nh, title = x.title, who = x.who, back = nback, at = nat, sel = nsel}
  fun set (id, f) = wins := List.map (fn x => if x.id = id then f x else x) wins
  fun front () = case wins of [] => 0 | x :: r => x.id
  fun draw_id id = case get id of None => () | Some x =>
    if x.back = 1 then
      (case open of Some o => tell o.back (x.frame, x.meta, x.ctl, x.w, x.h, x.title, x.who, x.at, x.sel) | None => ())
    else
      (let nj = ask x.ctl.history () in
         tell x.frame.update (prim look_surface (x.w, x.h, (if x.id = front () then 1 else 0), x.title, x.who,
                                                 List.length (ask x.meta.holds ()), List.length (ask x.meta.pending ()),
                                                 strip_n (x.w, nj), strip_n (x.w, nj) - 1)))
  fun colour s = if s = 0 then 2236962 else if s = 1 then 3055480 else if s = 2 then 12597547 else 6190208
  fun draw_trunk () = case trunk of None => ()
    | Some t => let nj = ask ctl.history () in
        tell t.update (prim look_trunk (w, List.map (fn s => ("seat " ^ Int.toString s, colour s)) here,
                                        strip_n (w - 330, nj), strip_n (w - 330, nj) - 1, Int.toString nj ^ " records"))
  fun mom (ms, k) = case ms of [] => []
    | (name, recs) :: r => prim look_moment (w - 54, 60 + 90 * k, 0, name, Int.toString recs ^ " records") @ mom (r, k + 1)
  fun draw_desk () = case desk of None => ()
    | Some d => tell d.update (prim look_desk (w, h) @ mom (moments, 0))
  fun activate id =
    let old = front () in
      if old = id then () else
      (case get id of None => ()
       | Some x => (wins := x :: List.filter (fn y => y.id <> id) wins; tell x.frame.front ();
                    List.app (fn (s, p) => tell p.front ()) seats;
                    (case get old of Some o => tell o.doc.active (0) | None => ());
                    tell x.doc.active (1); draw_id old; draw_id id))
  fun lay id = case get id of None => () | Some x =>
    (tell x.frame.place (x.x, x.y); tell x.frame.shape (prim surface_shape (x.w, x.h));
     tell x.content.shape (rect (x.w - 2, x.h - 33)); tell x.content.hide (x.back);
     tell x.doc.resized (x.w - 2, x.h - 33); draw_id id)
  fun tick () = (turns := turns + 1; draw_trunk ();
                 (case gatev of Some g => tell g.command ("show") | None => ()))

  on attach s via id =
    if id = 0 then
      (desk := Some s; draw_desk ();
       tell root.keys_to ((restrict self to View tag 0).it);
       tell root.seats_to ((restrict self to View tag 0).it);
       (ask root.make (0, 0, rect (w, 21), (restrict self to View tag 200000).it); ()))
    else if id = 200000 then (trunk := Some s; draw_trunk ())
    else ()
  on resized p = ()
  on active a = ()
  on command v = ()

  on window (title, who, x, y, ww, hh, doc, m, c) =
    let id = next in
    let f = ask root.make (x, y, prim surface_shape (ww, hh), (restrict self to View tag id).it) in
    let cs = ask f.make (1, 20, rect (ww - 2, hh - 33), (restrict self to View tag (id + 100000)).it) in
      (next := next + 1;
       wins := wins @ [{id = id, frame = f, content = cs, doc = doc, meta = m, ctl = c, x = x, y = y, w = ww, h = hh,
                        title = title, who = who, back = 0, at = 0 - 1, sel = 0}];
       tell doc.attach (cs); tell doc.resized (ww - 2, hh - 33); activate id; draw_id id; cs)
  on opener o = (open := Some o; tell o.shell ((restrict self to Wm tag 0).it))
  on gate g = gatev := Some g
  on chose (id, k) = (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, x.at, k)); draw_id id)
  on redraw () = (List.app (fn x => draw_id (x.id)) wins; draw_trunk (); draw_desk ())

  on event e via id =
    case e of
      Tick n => ()
    | Boot b => (click 880; tell self.redraw ())
    | Seat (s, sx, sy) =>
        (case find seats s of
           Some p => tell p.place (sx + 1, sy + 1)
         | None =>
             (let p = ask root.make (sx + 1, sy + 1, [("R", [0, 0, 90, 30], []), ("fill", [], [])],
                                     (restrict self to View tag (200001 + s)).it) in
                (seats := put seats s p; here := here @ [s];
                 tell p.update (prim look_seat (0 - 1, 0 - 1, colour s, "seat " ^ Int.toString s)); draw_trunk ())))
    | Key (s, code, ch, mods) =>
        (tick ();
         if prim band (mods, 8) <> 0 andalso ch = 109 then
           (let nj = ask ctl.history () in
              (moments := moments @ [("moment " ^ Int.toString (List.length moments + 1), nj)]; click 990; draw_desk ()))
         else (case get (front ()) of Some x => tell x.doc.event (e) | None => ()))
    | Down (s, lx, ly, gx, gy, mods) =>
        (tick ();
         if id = 0 orelse id >= 200000 then ()
         else if id >= 100000 then
           (activate (id - 100000); case get (id - 100000) of Some x => tell x.doc.event (e) | None => ())
         else
           (activate id;
            case get id of None => ()
            | Some x =>
                (let part = prim surface_part (x.w, x.h, lx, ly) in
                   (act := part; awin := id; ax := gx - x.x; ay := gy - x.y;
                    if part = 2 then                               -- the corner: turn it over, in place
                      (click 520; set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1 - x.back, 0 - 1, x.sel));
                       lay id)
                    else if part = 5 then                          -- the strip: the record under the pointer
                      (let nj = ask x.ctl.history () in
                         (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1, strip_rec (x.w, nj, prim strip_at (lx)), x.sel));
                          lay id))
                    else if part = 7 then (ax := x.w - gx; ay := x.h - gy)
                    else if part = 6 andalso x.back = 1 then
                      (case open of None => ()
                       | Some o =>
                           (let (kind, k) = ask o.pick (x.meta, x.w, x.h, lx, ly) in
                              if kind = 1 then (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, x.at, k)); draw_id id)
                              else if kind = 3 then tell o.edit (x.meta, x.sel, x.title)
                              else ()))
                    else ()))))
    | Move (s, gx, gy, mods) =>
        if act = 1 then
          (set (awin, fn x => wrec (x, gx - ax, (if gy - ay < 21 then 21 else gy - ay), x.w, x.h, x.back, x.at, x.sel));
           case get awin of Some x => tell x.frame.place (x.x, x.y) | None => ())
        else if act = 5 then
          (case get awin of None => ()
           | Some x =>
               (let nj = ask x.ctl.history () in
                  (set (awin, fn x => wrec (x, x.x, x.y, x.w, x.h, 1, strip_rec (x.w, nj, prim strip_at (gx - x.x)), x.sel));
                   draw_id awin)))
        else if act = 7 then
          (set (awin, fn x => wrec (x, x.x, x.y, (if gx + ax < 160 then 160 else gx + ax),
                                   (if gy + ay < 90 then 90 else gy + ay), x.back, x.at, x.sel));
           lay awin)
        else if id >= 100000 then (case get (id - 100000) of Some x => tell x.doc.event (e) | None => ())
        else ()
    | Up (s, gx, gy, mods) =>
        (let a = act in
           (act := 0;
            if a = 5 then                                         -- letting go of the strip: back to now
              (set (awin, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, 0 - 1, x.sel)); draw_id awin)
            else if id >= 100000 andalso id < 200000 then
              (case get (id - 100000) of Some x => tell x.doc.event (e) | None => ())
            else ();
            tick ()))
}
