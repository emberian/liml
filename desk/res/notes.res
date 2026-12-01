-- Notes: a text document.  One object per open note.  Type-checked and running (desk/README.md).
-- Typing, a caret, selection by click and shift-click, cut, copy, paste, select all, word wrap that
-- follows the window.  The text is one string; layout is prim wrap and prim char_at (desk/hol/qdText:
-- wrap_flat, char_at_caret), so where a click lands in the text is a function of the string and the font.

-- A note made by the opener holds the code of a handler; Command-Return installs its text into the
-- resident it came from (`into`), and what the kernel answers is shown under the text.
-- A note with a store and a name keeps its text there when told (Command-S): an effect on the world,
-- which a branch holds at its gate.
object note (clip : ref Clipboard, initial : str, inst : (ref Installer) option, into : (ref Meta) option,
             disk : (ref Port) option, name : str) : View = {
  state said  : str list = []
  state text  : str = initial
  state caret : int = 0
  state mark  : int = 0                     -- the other end of the selection
  state w     : int = 376
  state h     : int = 223
  state surf  : (ref Surface) option = None
  state lit   : int = 1

  fun lines () = prim wrap (0, w - 34, text)
  -- the line and column of a position, walking the wrapped lines
  fun where (ls, pos, row) = case ls of
      [] => (row, 0, "")
    | l :: r => if pos < size l orelse (case r of [] => True | x :: y => False) then (row, min (pos, size l), l)
                else where (r, pos - size l, row + 1)
  fun start (ls, row) = case ls of [] => 0 | l :: r => if row = 0 then 0 else size l + start (r, row - 1)
  fun line (ls, row) = case ls of [] => "" | l :: r => if row = 0 then l else line (r, row - 1)
  fun at (x, y) =
    let ls = lines () in
    let row = min (max ((y - 6) div 14, 0), max (List.length ls - 1, 0)) in
    let l = line (ls, row) in
    let col = prim char_at (0, l, x - 8) in
      start (ls, row) + (if col >= size l andalso col > 0 andalso substring (l, size l - 1, 1) = "\n"
                         then size l - 1 else col)
  fun rows (ls, k, lo, hi, pos) = case ls of
      [] => []
    | l :: r =>
        (let a = max (lo - pos, 0) in
         let b = min (hi - pos, size l) in
           (if a < b then
              [("ink", [prim sel_colour ()], []),
               ("rect", [8 + prim str_width (0, substring (l, 0, a)), 4 + 14 * k,
                         8 + prim str_width (0, substring (l, 0, b)), 18 + 14 * k], []), ("ink", [0], [])]
            else []) @ (("text", [8, 6 + 14 * k], [l]) :: rows (r, k + 1, lo, hi, pos + size l)))
  fun draw () = case surf of None => ()
    | Some s =>
        (let ls = lines () in
         let (row, col, l) = where (ls, caret, 0) in
         let cx = 8 + prim str_width (0, substring (l, 0, col)) in
           tell s.update (flat [[("ink", [16777215], []), ("rect", [0, 0, w, h], []), ("ink", [0], [])],
                                rows (ls, 0, min (caret, mark), max (caret, mark), 0),
                                (if lit = 1 andalso caret = mark then [("rect", [cx, 4 + 14 * row, cx + 1, 17 + 14 * row], [])] else []),
                                says (said, h - 14 * List.length said - 4)]))
  fun says (l, y) = case l of [] => []
    | t :: r => [("ink", [12597547], []), ("text", [8, y], [t]), ("ink", [0], [])] @ says (r, y + 14)
  fun edit (lo, hi, s) =
    (text := substring (text, 0, lo) ^ s ^ substring (text, hi, size text - hi);
     caret := lo + size s; mark := caret; draw ())
  fun selection () = substring (text, min (caret, mark), max (caret, mark) - min (caret, mark))

  on attach s = (surf := Some s; draw ())
  on resized (nw, nh) = (w := nw; h := nh; draw ())
  on active a = (lit := a; draw ())
  on command v =
    if v = "copy" then tell clip.put (selection (), [])
    else if v = "cut" then (tell clip.put (selection (), []); edit (min (caret, mark), max (caret, mark), ""))
    else if v = "paste" then (let (t, p) = ask clip.get () in edit (min (caret, mark), max (caret, mark), t))
    else if v = "all" then (mark := 0; caret := size text; draw ())
    else ()
  on event e = case e of
      Down (s, lx, ly, gx, gy, mods) =>
        (caret := at (lx, ly); (if prim band (mods, 1) = 0 then mark := caret else ()); draw ())
    | Key (s, code, ch, mods) =>
        if prim band (mods, 8) <> 0 andalso (ch = 13 orelse ch = 10) then
          (case (inst, into) of
             (Some i, Some m) =>
               (let r = ask i.install (m, text) in
                  (said := (case r of [] => ["installed: the resident is running this now"] | x :: y => r); draw ()))
           | x => ())
        else if prim band (mods, 8) <> 0 andalso ch = 115 then
          (case disk of
             Some d => (tell d.cmd (prim bytes ([2, 0, 0, 0, 0, size name]) ^ name ^ text);
                        said := ["told the store to keep this as " ^ name]; draw ())
           | None => ())
        else if prim band (mods, 8) <> 0 then
          (if ch = 99 then tell self.command ("copy") else if ch = 120 then tell self.command ("cut")
           else if ch = 118 then tell self.command ("paste") else if ch = 97 then tell self.command ("all") else ())
        else if ch = 8 orelse ch = 127 then
          (if caret <> mark then edit (min (caret, mark), max (caret, mark), "")
           else if caret > 0 then edit (caret - 1, caret, "") else ())
        else if ch = 13 orelse ch = 10 then edit (min (caret, mark), max (caret, mark), "\n")
        else if code = 80 then (caret := max (caret - 1, 0); mark := caret; draw ())
        else if code = 79 then (caret := min (caret + 1, size text); mark := caret; draw ())
        else if code = 82 orelse code = 81 then
          (let (row, col, l) = where (lines (), caret, 0) in
           let cx = 8 + prim str_width (0, substring (l, 0, col)) in
             (caret := at (cx, 6 + 14 * (if code = 82 then row - 1 else row + 1)); mark := caret; draw ()))
        else if ch >= 32 andalso ch < 127 then edit (min (caret, mark), max (caret, mark), prim glyph (ch))
        else ()
    | x => ()
}
