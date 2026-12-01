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

interface Opener = { back : (ref Surface * ref Meta * ref Ctl * int * int * str * str * int * int * int) -> unit ;
                     knows : (str * ref Ctl) -> unit ;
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

object opener (ctl : ref Ctl, clip : ref Clipboard, sys : ref Port) : View + Opener + Installer = {
  state wm   : (ref Wm) option = None
  state vats : (str * ref Ctl) list = []                         -- the control facet of each vat a window lives in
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

  fun show () = case surf of None => ()
    | Some s => tell s.update ([("ink", [16447462], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [2236962], []),
                                ("text", [8, 8], ["turned over so far: " ^ Int.toString n]),
                                ("text", [8, 24], ["last: " ^ last])])
  fun status name = case find (prim theorems ()) name of Some s => s | None => ""
  fun proofs cls =
    List.map (fn name => (name, status name))
             ((case find about cls of Some l => l | None => []) @ (case find about "*" of Some l => l | None => []))
  -- every reference in the state: the field it is in, where it leads, and whether the facet it names
  -- is live in the table of the vat that holds it (asked of that vat; a device port is always live)
  fun tables (st, k) = case nth vats k of
      None => []
    | Some (v, c) =>
        (if List.exists (fn (name, x) => List.exists (fn (vat, f, i) => vat = v) (prim refs (x))) st
         then [(v, ask c.facets ())] else []) @ tables (st, k + 1)
  fun wires (tbls, st) =
      List.concat (List.map (fn (k, v) =>
        List.map (fn (vat, f, ifc) =>
                    (k ^ "  " ^ ifc ^ " " ^ (if vat = "" then "port " else vat ^ "#") ^ Int.toString f,
                     (case find tbls vat of
                        Some fcs => (case List.filter (fn fc => fc.id = f) fcs of fc :: r => (if fc.live then 1 else 0) | [] => 0)
                      | None => 1)))
                 (prim refs (v))) st)
  fun paint (frame, w, h, title, who, st, hs, sel, ws, pend, cls, nj, k, said) =
    let cw = (w div 3 - 14) div 6 in
    let rows = back_rows h in
      tell frame.update (prim look_open (w, h, title, who,
          take (List.map (fn (name, v) => (name, prim clip (prim show (v), cw - 8))) st, rows div 2),
          take (List.map (fn t => prim clip (prim upto (substring (t, 3, size t - 3), " ="), cw)) hs, rows - min (List.length st, rows div 2) - 2),
          take ((case nth hs sel of Some t => prim wrap (0, w div 3 - 18, t) | None => []), rows),
          take (ws, max (rows - 5 - List.length pend, 2)),
          List.map (fn p => p.handler ^ "#" ^ Int.toString p.label ^ "  " ^ p.kind ^ " " ^ p.detail) pend,
          take (proofs cls, 4), strip_n (w, nj), strip_k (w, nj, k), said))

  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = ()
  on command v = ()
  on event e = ()

  -- draw the back of the resident behind m on its frame; `at` is a record of its vat's journal, or
  -- -1 for now; `sel` is which of its handlers the code column shows
  -- `deep` = 1 with a record chosen: the state is read from the past.  The vat is forked as it was
  -- after that record (Ctl.fork_at), the fork's own Meta is asked, and the fork's process is retired.
  on back (frame, m, c, w, h, title, who, at, sel, deep) =
    let nj = ask c.history () in
    let k = if at < 0 then nj - 1 else min (at, nj - 1) in
    let st = ask m.state () in
    let hs = ons (ask m.source ()) in
    let (cls, oid) = (case List.filter (fn o => o.meta = m) (ask c.objects ()) of o :: r => (o.class, o.id) | [] => ("", 0 - 1)) in
    let pend = ask m.pending () in
    let ws = wires (tables (st, 0), st) in
    let line = "record " ^ Int.toString k ^ "   " ^ prim rec_text (ask c.record (k)) in
      (paint (frame, w, h, title, who, st, hs, sel, ws, pend, cls, nj, k,
              line ^ (if at < 0 then "" else if deep = 1 then "   (asking the past...)" else "   (state: now; let go to see it then)"));
       last := title; n := n + 1; show ();
       if at >= 0 andalso deep = 1 then
         (let p = ask c.fork_at (k + 1) in
          let pv = (case prim ref_parts (p) of (v, f, i) => v) in
            ((case List.filter (fn o => o.id = oid) (ask p.objects ()) of
                o :: r => paint (frame, w, h, title, who, ask o.meta.state (), hs, sel, ws, pend, cls, nj, k,
                                 line ^ "   STATE AS IT WAS THEN (fork " ^ pv ^ ")")
              | [] => paint (frame, w, h, title, who, [], hs, sel, ws, pend, cls, nj, k,
                             line ^ "   this resident did not exist yet"));
             tell sys.cmd (prim chr (3) ^ pv)))
       else ())

  on shell s = wm := Some s
  on knows (v, c) = vats := put vats v c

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
         (let ed = new note (clip, t, Some ((restrict self to Installer tag 0).it), Some m, None, "") in
            (pads := pads + 1;
             ask w.window ("code of " ^ title, "note 0", 300 + 24 * pads, 280 + 24 * pads, 420, 200, ed.it, ed.meta, ctl); ()))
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
  -- a press on the bars lets what is held through
  on event e = (case e of
      Down (s, lx, ly, gx, gy, mods) => (if lx > w - 160 then (released := released + ask ctl.enact (); show ()) else show ())
    | x => ())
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

-- the vat a control facet belongs to, as text; and the vat a fork was made from (a fork of v is v.n)
fun vat_of c = case prim ref_parts (c) of (v, f, i) => v
fun cut_dot (s, i) = if i <= 0 then "" else if prim str_sub (s, i) = 46 then substring (s, 0, i) else cut_dot (s, i - 1)
fun origin_of v = cut_dot (v, size v - 1)

-- The shell holds the root surface.  A window is a frame it draws and a content surface the resident
-- draws.  What a seat is doing (dragging, resizing, scrubbing) is state, per seat, so a capture taken
-- in the middle of a gesture holds the gesture, and two people can each have one.
--
-- Moments and branches are cards at the right of the desktop.  A moment is a number of records of
-- this vat's journal; pressing it forks the vat as it was then (Ctl.fork_at) and asks the machine
-- for a viewport for the fork: a second desktop, alive, beside this one.  Command-F forks now.  In
-- the fork, Command-K keeps it: what it held at its gate is enacted, and this desktop's viewport is
-- put away.  Pressing a branch's card keeps this desktop instead: the branch is dropped and retired.
object shell (root : ref Surface, sound : ref Port, sys : ref Port, ctl : ref Ctl, w : int, h : int) : View + Wm = {
  state wins  : { id : int, frame : ref Surface, content : ref Surface, doc : ref View, meta : ref Meta,
                  ctl : ref Ctl, x : int, y : int, w : int, h : int, title : str, who : str, back : int,
                  at : int, sel : int } list = []                -- front first
  state next  : int = 1
  state trunk : (ref Surface) option = None
  state desk  : (ref Surface) option = None
  state open  : (ref Opener) option = None                       -- the opener, once it has a window
  state gatev : (ref View) option = None
  state moments  : (str * int) list = []                         -- a name, and how many records it is
  state branches : (str * ref Ctl) list = []                     -- the forks of this desktop that have a viewport
  state isbranch : int = 0                                       -- 1 when the machine says this vat's console is a branch's
  state kept  : int = 0                                          -- 1 in a branch that was kept: its gate stays open
  state turns : int = 0                                          -- inputs this shell has routed
  state holds : (int * (int * int * int * int)) list = []        -- seat: the part held, of which window, and where
  state seats : (int * ref Surface) list = []                    -- the pointers of seats 1 to 3
  state here  : int list = [0]                                   -- the seats that have been heard from

  fun click (hz) = tell sound.cmd (prim note (0, 0, hz, 30, 60))
  fun get id = case List.filter (fn x => x.id = id) wins of x :: r => Some x | [] => None
  fun wrec (x, nx, ny, nw, nh, nback, nat, nsel) =
    {id = x.id, frame = x.frame, content = x.content, doc = x.doc, meta = x.meta, ctl = x.ctl,
     x = nx, y = ny, w = nw, h = nh, title = x.title, who = x.who, back = nback, at = nat, sel = nsel}
  fun set (id, f) = wins := List.map (fn x => if x.id = id then f x else x) wins
  fun front () = case wins of [] => 0 | x :: r => x.id
  fun draw_back (id, deep) = case (get id, open) of
      (Some x, Some o) => tell o.back (x.frame, x.meta, x.ctl, x.w, x.h, x.title, x.who, x.at, x.sel, deep)
    | y => ()
  fun draw_id id = case get id of None => () | Some x =>
    if x.back = 1 then draw_back (id, 0)
    else
      (let nj = ask x.ctl.history () in
         tell x.frame.update (prim look_surface (x.w, x.h, (if x.id = front () then 1 else 0), x.title, x.who,
                                                 List.length (ask x.meta.holds ()), List.length (ask x.meta.pending ()),
                                                 strip_n (x.w, nj), strip_n (x.w, nj) - 1)))
  fun colour s = if s = 0 then 2236962 else if s = 1 then 3055480 else if s = 2 then 12597547 else 6190208
  fun draw_trunk () = case trunk of None => ()
    | Some t => let nj = ask ctl.history () in
        tell t.update (prim look_trunk (w, List.map (fn s => ("seat " ^ Int.toString s, colour s)) here,
                                        strip_n (w - 330, nj), strip_n (w - 330, nj) - 1,
                                        (if isbranch = 1 then "branch " ^ vat_of ctl ^ "   " else "") ^ Int.toString nj ^ " records"))
  fun mom (ms, k) = case ms of [] => []
    | (name, recs) :: r => prim look_moment (w - 54, 60 + 90 * k, 0, name, Int.toString recs ^ " records") @ mom (r, k + 1)
  fun brs (bs, k) = case bs of [] => []
    | (name, b) :: r => prim look_moment (w - 54, 60 + 90 * k, 1, name, "alive") @ brs (r, k + 1)
  fun draw_desk () = case desk of None => ()
    | Some d => tell d.update (flat [prim look_desk (w, h), mom (moments, 0), brs (branches, List.length moments)])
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
                 (if kept = 1 then (ask ctl.enact (); ()) else ());
                 (case gatev of Some g => tell g.command ("show") | None => ()))
  -- a fork of this vat as it was after n records (n < 0: as it is), with a viewport of its own
  fun branch_at (n, name) =
    let b = (if n < 0 then ask ctl.fork () else ask ctl.fork_at (n)) in
      (tell sys.cmd (prim chr (2) ^ prim chr (1) ^ vat_of b);
       branches := branches @ [(name ^ " " ^ vat_of b, b)]; click 660; draw_desk ())

  on attach s via id =
    if id = 0 then
      (desk := Some s; draw_desk ();
       tell root.keys_to ((restrict self to View tag 0).it);
       tell root.seats_to ((restrict self to View tag 0).it);
       (ask root.make (0, 0, rect (w, 21), (restrict self to View tag 200000).it); ()))
    else if id = 200000 then (trunk := Some s; draw_trunk ())
    else if id = 200100 then
      tell s.update (prim look_branch (w, h, "a branch of desktop " ^ origin_of (vat_of ctl) ^ ": Command-K keeps it", 1))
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
       (case open of Some o => tell o.knows (vat_of c, c) | None => ());
       tell doc.attach (cs); tell doc.resized (ww - 2, hh - 33); activate id; draw_id id; cs)
  on opener o = (open := Some o; tell o.shell ((restrict self to Wm tag 0).it); tell o.knows (vat_of ctl, ctl))
  on gate g = gatev := Some g
  on chose (id, k) = (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, x.at, k)); draw_id id)
  on redraw () = (List.app (fn x => draw_id (x.id)) wins; draw_trunk (); draw_desk ())

  on event e via id =
    case e of
      Tick n => ()
    | Boot b =>
        -- the machine started: every button is up, but what each seat held it still holds (the next
        -- press lets go); a vat that wakes as a branch marks its edge
        (click 880;
         (if b = 1 andalso isbranch = 0 then
            (isbranch := 1; branches := [];
             (ask root.make (0, 0, [("R", [0, 0, w, h], []), ("R", [2, 20, w - 2, h - 2], []), ("di", [], []), ("fill", [], [])],
                             (restrict self to View tag 200100).it); ()))
          else ());
         tell self.redraw ())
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
         if prim band (mods, 8) <> 0 andalso ch = 109 then                        -- Command-M: keep this moment
           (let nj = ask ctl.history () in
              (moments := moments @ [("moment " ^ Int.toString (List.length moments + 1), nj)]; click 990; draw_desk ()))
         else if prim band (mods, 8) <> 0 andalso ch = 102 then branch_at (0 - 1, "branch")   -- Command-F: fork now
         else if prim band (mods, 8) <> 0 andalso ch = 107 andalso isbranch = 1 then        -- Command-K: keep this branch
           (ask ctl.enact (); kept := 1; click 440;
            tell sys.cmd (prim chr (2) ^ prim chr (0) ^ origin_of (vat_of ctl)); draw_trunk ())
         else (case get (front ()) of Some x => tell x.doc.event (e) | None => ()))
    | Down (s, lx, ly, gx, gy, mods) =>
        (tick ();
         if id = 0 then
           -- the desktop: a card at the right.  A moment comes alive beside this desktop; a branch is dropped.
           (if gx > w - 60 andalso gy >= 60 then
              (let k = (gy - 60) div 90 in
                 (case nth moments k of
                    Some (name, recs) => branch_at (recs, name)
                  | None =>
                      (case nth branches (k - List.length moments) of
                         None => ()
                       | Some (name, b) =>
                           (ask b.drop (); tell sys.cmd (prim chr (3) ^ vat_of b); click 330;
                            branches := List.filter (fn (n2, b2) => n2 <> name) branches; draw_desk ()))))
            else ())
         else if id >= 200000 then ()
         else if id >= 100000 then
           (activate (id - 100000); case get (id - 100000) of Some x => tell x.doc.event (e) | None => ())
         else
           (activate id;
            case get id of None => ()
            | Some x =>
                (let part = prim surface_part (x.w, x.h, lx, ly) in
                   (holds := put holds s (part, id, (if part = 7 then x.w - gx else gx - x.x), (if part = 7 then x.h - gy else gy - x.y));
                    if part = 2 then                               -- the corner: turn it over, in place
                      (click 520; set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1 - x.back, 0 - 1, x.sel));
                       lay id)
                    else if part = 5 then                          -- the strip: the record under the pointer
                      (let nj = ask x.ctl.history () in
                         (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, 1, strip_rec (x.w, nj, prim strip_at (lx)), x.sel));
                          lay id))
                    else if part = 6 andalso x.back = 1 then
                      (case open of None => ()
                       | Some o =>
                           (let (kind, k) = ask o.pick (x.meta, x.w, x.h, lx, ly) in
                              if kind = 1 then (set (id, fn x => wrec (x, x.x, x.y, x.w, x.h, x.back, x.at, k)); draw_id id)
                              else if kind = 3 then tell o.edit (x.meta, x.sel, x.title)
                              else ()))
                    else ()))))
    | Move (s, gx, gy, mods) =>
        (case find holds s of
           None => (if id >= 100000 andalso id < 200000 then (case get (id - 100000) of Some x => tell x.doc.event (e) | None => ()) else ())
         | Some (act, awin, ax, ay) =>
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
             else if id >= 100000 andalso id < 200000 then (case get (id - 100000) of Some x => tell x.doc.event (e) | None => ())
             else ())
    | Up (s, gx, gy, mods) =>
        ((case find holds s of
            Some (act, awin, ax, ay) =>
              (holds := del holds s;
               -- letting go of the strip: the record stays chosen, and the state is read as it was then
               if act = 5 then draw_back (awin, 1) else ())
          | None => ());
         (if id >= 100000 andalso id < 200000 then (case get (id - 100000) of Some x => tell x.doc.event (e) | None => ()) else ());
         tick ())
}
