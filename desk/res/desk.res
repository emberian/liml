-- The desktop: what the first vat installs.  Type-checked and running (desk/README.md).

interface Input = { device : (int * int * str) -> unit }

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
         let sh = new shell (root, sound, ctl, 1024, 768) in
         let wm = sh.it in
         let back = ask root.make (0, 0, rect (1024, 768), wm) in
         let op = new opener (ctl) in
         let g = new gate (ctl, 1024) in
         let fs = new face (sh.meta, 5) in
         let fc = new face (comp.meta, 5) in
         let n1 = new note (c.it, "Nothing here is furniture.\n\nPress a corner: the thing turns over and you are\nlooking at the resident. Drag its strip: its journal.\nCommand-M keeps this moment.\n") in
           (inp := Some comp.it;
            tell wm.opener (op.it); tell wm.gate (g.it);
            ask wm.window ("Gate", "gate 0", 0, 705, 1024, 63, g.it, g.meta, ctl);
            ask wm.window ("Shell", "shell 0", 40, 540, 300, 112, fs.it, sh.meta, ctl);
            ask wm.window ("Compositor", "compositor 0", 350, 540, 300, 112, fc.it, comp.meta, ctl);
            ask wm.window ("Opener", "opener 0", 660, 540, 320, 112, op.it, op.meta, ctl);
            ask wm.window ("Read Me", "note 0", 40, 44, 380, 230, n1.it, n1.meta, ctl);
            tell comp.it.device (d)))
}
