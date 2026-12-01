-- The desktop: what the first vat installs.  Type-checked and running (desk/README.md).

interface Input = { device : (int * int * str) -> unit }

-- A counter that asks a keeper before it changes, and a keeper that answers when a person presses it.
-- Between the two, the counter's request is a strand: it sits on the counter's back until answered.
datatype action = Add | Reset
datatype verdict = No | Yes | ..
interface Keeper = { may : action -> verdict }

object counter (keeper : ref Keeper) : View = {
  state n    : int = 0
  state said : str = ""
  state surf : (ref Surface) option = None
  fun show () = case surf of None => ()
    | Some s => tell s.update (flat [[("ink", [16777215], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [0], []),
                                      ("face", [1], []), ("text", [12, 12], ["n = " ^ Int.toString n]), ("face", [0], [])],
                                     prim look_button (12, 40, 92, 62, 0, 0, "Add 1"),
                                     prim look_button (104, 40, 184, 62, 0, 0, "Reset"),
                                     [("ink", [6190208], []), ("text", [12, 74], [said]), ("ink", [0], [])]])
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = ()
  on command v = ()
  on event e = case e of
      Down (s, lx, ly, gx, gy, mods) =>
        if ly >= 40 andalso ly < 62 andalso lx < 190 then
          (let a = if lx < 98 then Add else Reset in
             (said := "asking the keeper"; show ();
              ((case ask keeper.may (a) of
                  Yes => (n := (case a of Add => n + 1 | Reset => 0); said := "")
                | No  => said := "the keeper said no")
               handle Refused r => said := "the keeper cannot be asked: " ^ prim show (r));
              show ()))
        else ()
    | x => ()
}

object keeper () : View + Keeper = {
  state asked   : int = 0
  state waiting : (ref Resolver) list = []
  state surf    : (ref Surface) option = None
  fun show () = case surf of None => ()
    | Some s => tell s.update (flat [[("ink", [16777215], []), ("rect", [0, 0, 2000, 2000], []), ("ink", [0], []),
                                      ("text", [12, 10], ["asked " ^ Int.toString asked ^ " times; " ^
                                                          Int.toString (List.length waiting) ^ " waiting for an answer"])],
                                     prim look_button (12, 34, 92, 56, (case waiting of [] => 2 | x :: r => 0), 0, "Yes"),
                                     prim look_button (104, 34, 184, 56, (case waiting of [] => 2 | x :: r => 0), 0, "No")])
  on attach s = (surf := Some s; show ())
  on resized p = ()
  on active a = ()
  on command v = ()
  -- the reply is owed, and kept as a value until a person gives it
  on may a = (let s = defer in (asked := asked + 1; waiting := waiting @ [s]; show (); Yes))
  on event e = case e of
      Down (s, lx, ly, gx, gy, mods) =>
        if ly >= 34 andalso ly < 56 andalso lx < 190 then
          (case waiting of
             [] => ()
           | w :: r => (tell w.resolve ((if lx < 98 then Yes else No)); waiting := r; show ()))
        else ()
    | x => ()
}

-- The first object.  It is handed the machine's ports, its vat's control facet and the program it was
-- installed with, and builds the desktop when the machine first speaks (the BOOT event).  After that
-- every device record goes to the compositor.
object desk (sys : ref Port, screen : ref Port, clock : ref Port, sound : ref Port, store : ref Port,
             ctl : ref Ctl, src : ast list) : Input = {
  state inp : (ref Comp) option = None
  on device d =
    case inp of
      Some c => tell c.device (d)
    | None =>
        (let comp = new compositor (screen, 1024, 768) in
         let root = (restrict comp.it to Surface tag 0).it in
         let c = new clipboard () in
         let sh = new shell (root, sound, sys, ctl, 1024, 768) in
         let wm = sh.it in
         let back = ask root.make (0, 0, rect (1024, 768), wm) in
         let op = new opener (ctl, c.it, sys) in
         let g = new gate (ctl, 1024) in
         let fs = new face (sh.meta, 8) in
         let fc = new face (comp.meta, 8) in
         let n1 = new note (c.it, "Nothing here is furniture.\n\nPress a corner: the thing turns over and you are\nlooking at the resident. Press a verb to read its\ncode; press the code to edit it, Command-Return\ninstalls it while the resident runs.\nCommand-M keeps this moment; Command-F forks.\nCommand-S keeps this text in the store.\n", None, None, Some store, "ReadMe") in
           (inp := Some comp.it;
            tell wm.opener (op.it); tell wm.gate (g.it);
            ask wm.window ("Gate", "gate 0", 0, 705, 1024, 63, g.it, g.meta, ctl);
            ask wm.window ("Shell", "shell 0", 20, 500, 470, 195, fs.it, sh.meta, ctl);
            ask wm.window ("Compositor", "compositor 0", 500, 500, 470, 195, fc.it, comp.meta, ctl);
            ask wm.window ("Opener", "opener 0", 360, 290, 610, 200, op.it, op.meta, ctl);
            ask wm.window ("Read Me", "note 0", 20, 34, 330, 180, n1.it, n1.meta, ctl);
            -- the keeper is a vat of its own, spawned from the program this vat was installed with
            (case check src as keeper of
               Err es => ()
             | Ok kc =>
                 (let k = spawn kc () in
                  let kk = restrict (k.it :> ref Keeper) to Keeper tag 1 in
                  let ct = new counter (kk.it) in
                  let kv = (case prim ref_parts (k.ctl) of (v, f, i) => v) in
                    (ask wm.window ("Counter", "counter 0", 360, 34, 610, 246, ct.it, ct.meta, ctl);
                     ask wm.window ("Keeper", "keeper " ^ kv, 20, 224, 330, 266, k.it, k.meta, k.ctl); ())));
            tell comp.it.device (d)))
}
