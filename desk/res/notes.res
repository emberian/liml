-- Notes: a text document.  One object per open note.  PARSES with the language's parser (desk/res/check.sh); NOT YET RUN (see desk/README.md).
-- Typing, a caret, selection by click and shift-click, cut, copy, paste, select all, word wrap that
-- follows the window, a status line.  The text is one string; layout is prim wrap and prim char_at
-- (desk/hol/qdText: wrap_flat, char_at_caret), so where a click lands in the text is a function of the
-- string and the font.

fun min (a, b) = if a < b then a else b
fun max (a, b) = if a < b then b else a

object note (wm : ref Wm, clip : ref Clipboard, initial : str) : View = {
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
    | l :: r => if pos < size l orelse (case r of [] => True | _ => False) then (row, min (pos, size l), l)
                else where (r, pos - size l, row + 1)
  fun start (ls, row) = case ls of [] => 0 | l :: r => if row = 0 then 0 else size l + start (r, row - 1)
  fun line (ls, row) = case ls of [] => "" | l :: r => if row = 0 then l else line (r, row - 1)
  fun count ls = case ls of [] => 0 | l :: r => 1 + count r
  fun at (x, y) =
    let ls = lines () in
    let row = min (max ((y - 6) div 14, 0), max (count ls - 1, 0)) in
    let l = line (ls, row) in
    let col = prim char_at (0, l, x - 8) in
      start (ls, row) + (if col >= size l andalso col > 0 andalso substring (l, size l - 1, 1) = "\n"
                         then size l - 1 else col)
  fun rows (ls, k, lo, hi, pos) = case ls of
      [] => []
    | l :: r =>
        let a = max (lo - pos, 0) in
        let b = min (hi - pos, size l) in
          append (if a < b then
             [("ink", [prim sel_colour ()], []),
              ("rect", [8 + prim str_width (0, substring (l, 0, a)), 4 + 14 * k,
                        8 + prim str_width (0, substring (l, 0, b)), 18 + 14 * k], []), ("ink", [0], [])]
           else []) (("text", [8, 6 + 14 * k], [l]) :: rows (r, k + 1, lo, hi, pos + size l))
  fun draw () = case surf of None => ()
    | Some s =>
        let ls = lines () in
        let (row, col, l) = where (ls, caret, 0) in
        let cx = 8 + prim str_width (0, substring (l, 0, col)) in
          (s ! update (flat [[("ink", [16777215], []), ("rect", [0, 0, w, h], []), ("ink", [0], [])],
                             rows (ls, 0, min (caret, mark), max (caret, mark), 0),
                             (if lit = 1 andalso caret = mark then [("rect", [cx, 4 + 14 * row, cx + 1, 17 + 14 * row], [])] else []),
                             prim look_vscroll (w - 16, 0, h, 0, max (h - 32, 0), 0, 0)]);
           wm ! status (Int.toString (size text) ^ " characters"))
  fun put (lo, hi, s) =
    (text := substring (text, 0, lo) ^ s ^ substring (text, hi, size text - hi);
     caret := lo + size s; mark := caret; draw ())
  fun selection () = substring (text, min (caret, mark), max (caret, mark) - min (caret, mark))

  on attach s = (surf := Some s; draw ())
  on resized (nw, nh) = (w := nw; h := nh; draw ())
  on active a = (lit := a; draw ())
  on command v =
    if v = "copy" then clip ! put (selection (), [])
    else if v = "cut" then (clip ! put (selection (), []); put (min (caret, mark), max (caret, mark), ""))
    else if v = "paste" then (let (t, p) = ask clip.get () in put (min (caret, mark), max (caret, mark), t))
    else if v = "all" then (mark := 0; caret := size text; draw ())
    else if v = "close" then wm ! close ()
    else ()
  on event e = case e of
      Down (lx, ly, gx, gy, mods) =>
        (caret := at (lx, ly); (if prim band (mods, 1) = 0 then mark := caret else ()); draw ())
    | Move (gx, gy, mods) => ()
    | Up p => ()
    | Tick n => ()
    | Key (code, ch, mods) =>
        if ch = 8 orelse ch = 127 then
          (if caret <> mark then put (min (caret, mark), max (caret, mark), "")
           else if caret > 0 then put (caret - 1, caret, "") else ())
        else if ch = 13 orelse ch = 10 then put (min (caret, mark), max (caret, mark), "\n")
        else if code = 80 then (caret := max (caret - 1, 0); mark := caret; draw ())
        else if code = 79 then (caret := min (caret + 1, size text); mark := caret; draw ())
        else if code = 82 orelse code = 81 then
          (let (row, col, l) = where (lines (), caret, 0) in
           let cx = 8 + prim str_width (0, substring (l, 0, col)) in
             (caret := at (cx, 6 + 14 * (if code = 82 then row - 1 else row + 1)); mark := caret; draw ()))
        else if ch >= 32 andalso ch < 127 then put (min (caret, mark), max (caret, mark), prim glyph (ch))
        else ()
}

fun note_menus () =
  [Menu ("File", [("New Note", 78, 0, "new"), ("", 0, 0, ""), ("Close", 87, 0, "close")]),
   Menu ("Edit", [("Cut", 88, 0, "cut"), ("Copy", 67, 0, "copy"), ("Paste", 86, 0, "paste"),
                  ("", 0, 0, ""), ("Select All", 65, 0, "all")])]
