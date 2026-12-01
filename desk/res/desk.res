-- The desktop: what the first vat installs.  PARSES with the language's parser (desk/res/check.sh); NOT YET RUN (see desk/README.md).
-- The Finder over a catalog, the About box, and the wiring of compositor, window manager and clipboard.

interface Catalog = { query list : unit -> (str * int) list ; add : (str * int) -> unit ; take : str -> unit }

-- a folder: names to kinds (1 folder 2 document 5 application).  In the whole design (G3.md) the values
-- are references to saved images in the store; here they are kinds, and the store is res's to supply.
object catalog (initial : (str * int) list) : Catalog = {
  state items : (str * int) list = initial
  on list () = items
  on add it = items := append items [it]
  on take name = items := filter (fn (n, k) => n <> name) items
}

-- A Finder window: icons on a grid.  A press selects, a second press on the selection opens, a drag
-- moves the icon; dropping on the trash moves the name to the trash catalog, and Undo moves it back.
object finder (wm : ref Wm, here : ref Catalog, trash : ref Catalog, opener : ref View, name : str) : View = {
  state surf : (ref Surface) option = None
  state sel  : str = ""
  state w    : int = 418
  state h    : int = 243
  state last : (str * int) list = []        -- what Undo puts back
  fun cell k = (24 + 96 * (k mod (max (w div 96, 1))), 14 + 76 * (k div (max (w div 96, 1))))
  fun icons (its, k) = case its of [] => []
    | (n, kind) :: r => append (let (x, y) = cell k in prim look_icon (x, y, kind, if n = sel then 1 else 0, n)) (icons (r, k + 1))
  fun pick (its, k, px, py) = case its of [] => ""
    | (n, kind) :: r => let (x, y) = cell k in
        if px >= x - 20 andalso px < x + 52 andalso py >= y andalso py < y + 52 then n else pick (r, k + 1, px, py)
  fun draw () = case surf of None => ()
    | Some s => let its = ask here.list () in
        (s ! update (append [("ink", [16777215], []), ("rect", [0, 0, w, h], [])] (icons (its, 0)));
         wm ! status (Int.toString (count its) ^ " items"))
  fun count l = case l of [] => 0 | x :: r => 1 + count r
  on attach s = (surf := Some s; draw ())
  on resized (nw, nh) = (w := nw; h := nh; draw ())
  on active a = ()
  on command v =
    if v = "close" then wm ! close ()
    else if v = "trash" then
      (if sel = "" then () else
         (last := filter (fn (n, k) => n = sel) (ask here.list ());
          map (fn it => trash ! add (it)) last; here ! take (sel); sel := ""; draw ()))
    else if v = "undo" then
      (map (fn (n, k) => (trash ! take (n); here ! add (n, k))) last; last := []; draw ())
    else if v = "newfolder" then (here ! add ("untitled folder", 1); draw ())
    else if v = "open" then opener ! command (sel)
    else ()
  on event e = case e of
      Down (lx, ly, gx, gy, mods) =>
        let n = pick (ask here.list (), 0, lx, ly) in
          if n <> "" andalso n = sel then opener ! command (n) else (sel := n; draw ())
    | _ => ()
}

-- The first object.  It is handed the ports and builds the desktop.
object desk (screen : ref Port, sound : ref Port, ctl : ref Ctl) : View + Input = {
  state inp  : (ref Input) option = None      -- device records go to the compositor
  state wmr  : (ref Wm) option = None
  state clip : (ref Clipboard) option = None
  state docs : (ref Catalog) option = None
  state bin  : (ref Catalog) option = None
  state n    : int = 0
  fun open_note (wm, c, title, text) =
    let d = new note (wm, c, text) in (ask wm.window (title, "note", 300 + 24 * n, 110 + 24 * n, 380, 260, d.it, d.meta); n := n + 1)
  on attach s = s ! update (flat [prim look_desk (1024, 768), prim look_icon (950, 40, 4, 0, "Store"), prim look_icon (950, 680, 3, 0, "Trash")])
  on resized p = ()
  on active a = ()
  on event e = ()
  on command v = case (wmr, clip, docs, bin) of
      (Some wm, Some c, Some here, Some trash) =>
        if v = "new" then open_note (wm, c, "untitled", "")
        else if v = "Documents" orelse v = "Stacks" then
          (let f = new finder (wm, here, trash, self, v) in ask wm.window (v, "catalog", 90, 300, 420, 280, f.it, f.meta); ())
        else open_note (wm, c, v, "")
    | _ => ()
  on device d = (case inp of Some c => c ! device (d) | None => ())
  on boot () =
    let comp = new compositor (screen, 1024, 768) in
    let root = restrict comp.it to Surface tag 0 in
    let rs = root.it in
    let c = new clipboard () in
    let wmo = new shell (rs, sound, ctl, 1024, 768) in
    let back = ask rs.make (0, 0, rect (1024, 768), wmo.it) in
    let op = new opener () in
    let g = new gate (ctl) in
    let wm = wmo.it in
    let here = new catalog ([("Documents", 1), ("Stacks", 1), ("Read Me", 2), ("Chores", 2), ("Notes", 5)]) in
    let trash = new catalog ([]) in
      (inp := Some comp.it; wmr := Some wm; clip := Some c.it; docs := Some here.it; bin := Some trash.it;
       let f = new finder (wm, here.it, trash.it, self, "Store") in
         (wm ! opener (op.it);
          ask wm.window ("Opener", "opener", 640, 420, 340, 120, op.it, op.meta);
          ask wm.window ("Shell", "shell", 40, 560, 300, 110, op.it, wmo.meta);
          ask wm.window ("Compositor", "compositor", 350, 560, 300, 110, op.it, comp.meta);
          ask wm.window ("Gate", "gate", 0, 700, 1024, 63, g.it, g.meta);
          ask wm.window ("Store", "catalog", 90, 300, 420, 280, f.it, f.meta);
          open_note (wm, c.it, "Read Me", "Nothing here is furniture.\n\nPress a corner: the thing turns over and you are\nlooking at the resident. Drag its strip: it is as\nit was. Command-M keeps this moment. Command-F\nforks: two desktops, both alive; 1 or 2 chooses.\n")))
}
