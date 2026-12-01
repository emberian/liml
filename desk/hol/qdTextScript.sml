(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  Text.  A font is a table from character code to glyph (advance, bitmap
  rows).  Laying out a string is looking up each code: the result is a
  function of the string and the font and of nothing else (no device, no
  rasteriser, no metrics reported from outside).  Drawing text is filling
  the region `Text x y (layout font codes)` of qdRegion, so the pixels of
  text are under rgn_row_has like every other shape.

  Styles are QuickDraw's: bold is the glyph smeared one pixel right, large
  is the region doubled (qdRegion.Dbl).

  Theorems:
    layout_append, width_append
        layout is a homomorphism; widths add (there is no kerning)
    text_has_append
        the pixels of a string are the pixels of its parts, the second part
        moved right by the width of the first
    char_at_caret
        hit-testing text is the inverse of layout: a point inside the cell
        of the character after a prefix finds the length of that prefix
    wrap_flat
        breaking into lines loses and invents no character
*)
Theory qdText
Ancestors
  arithmetic list rich_list pair option integer resBase qdRow qdRegion
Libs
  intLib

(* a font: (code, (advance, rows)) list; a missing code is a blank of 4 *)
Definition look_def:
  (look [] (c:num) = ((4:num), ([] : bool list list))) ∧
  (look ((k, g)::fs) c = if k = c then g else look fs c)
End

Definition layout_def:
  (layout font [] = []) ∧
  (layout font (c::cs) = look font c :: layout font cs)
End

Definition text_rgn_def:
  text_rgn font (x:int) (y:int) cs = Text x y (layout font cs)
End

Definition text_width_def:
  text_width font cs = text_adv (layout font cs)
End

(* which character cell holds pen offset x *)
Definition char_at_g_def:
  (char_at_g [] (x:int) = (0:num)) ∧
  (char_at_g (((adv:num), (rows : bool list list))::gs) x =
    if x < n2i adv then 0 else SUC (char_at_g gs (isub x (n2i adv))))
End

Definition char_at_def:
  char_at font cs (x:int) = char_at_g (layout font cs) x
End

Theorem layout_length[simp]:
  ∀cs. LENGTH (layout font cs) = LENGTH cs
Proof
  Induct >> simp[layout_def]
QED

Theorem layout_append:
  ∀a b. layout font (a ++ b) = layout font a ++ layout font b
Proof
  Induct >> simp[layout_def]
QED

Theorem text_adv_append:
  ∀a b. text_adv (a ++ b) = text_adv a + text_adv b
Proof
  Induct >> simp[text_adv_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[text_adv_def]
QED

Theorem width_append:
  text_width font (a ++ b) = text_width font a + text_width font b
Proof
  simp[text_width_def, layout_append, text_adv_append]
QED

Theorem cell_arith[local]:
  (x:int) - (&a + &b) = x - &a - &b ∧
  (0 ≤ d ⇒ ¬(&a + &b + d < (&a):int)) ∧ ((&a + &b + d) - &a = &b + d:int) ∧
  (0 + d = d:int)
Proof
  intLib.ARITH_TAC
QED

Theorem text_has_append:
  ∀a b x y.
    text_has (a ++ b) x y ⇔ text_has a x y ∨ text_has b (x - &text_adv a) y
Proof
  Induct >> simp[text_has_def, text_adv_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[text_has_def, text_adv_def, GSYM integerTheory.INT_ADD, cell_arith] >>
  metis_tac[]
QED

(* Hit-testing text is the inverse of layout. *)
Theorem char_at_caret:
  ∀a c b d.
    0 ≤ d ∧ d < &FST (look font c) ⇒
    char_at font (a ++ c::b) (&text_width font a + d) = LENGTH a
Proof
  simp[char_at_def, text_width_def] >> Induct >> rpt gen_tac >> strip_tac
  >- (Cases_on `look font c` >>
      gvs[layout_def, text_adv_def, char_at_g_def, cell_arith]) >>
  Cases_on `look font h` >>
  simp[layout_def, text_adv_def, char_at_g_def,
       GSYM integerTheory.INT_ADD, cell_arith] >>
  first_x_assum drule_all >> simp[layout_def]
QED

(* ---------- styles ---------- *)

Definition smear1_def:
  (smear1 prev [] = [prev]) ∧
  (smear1 prev (b::bs) = (b ∨ prev) :: smear1 b bs)
End

Definition smear_rows_def:
  (smear_rows [] = []) ∧
  (smear_rows (r::rs) = smear1 F r :: smear_rows rs)
End

Definition bold_font_def:
  (bold_font [] = []) ∧
  (bold_font (((k:num), ((adv:num), rows))::fs) =
    (k, (adv + 1, smear_rows rows)) :: bold_font fs)
End

(* ---------- lines ---------- *)

(* Greedy word wrap to width w.  State: finished lines (newest first), the
   current line and the current word (both newest character first) with
   their widths.  A newline (10) ends a line and stays at its end; a space
   (32) ends a word; a word that does not fit starts the next line; a word
   wider than a line is broken. *)
Definition wrap_go_def:
  (wrap_go font (w:num) [] lines line (lw:num) word (ww:num) =
    REVERSE (REVERSE (word ++ line) :: lines)) ∧
  (wrap_go font w (c::cs) lines line lw word ww =
    if c = 10 then
      wrap_go font w cs (REVERSE (c :: (word ++ line)) :: lines) [] 0 [] 0
    else if c = 32 then
      wrap_go font w cs lines (c :: (word ++ line))
              (lw + ww + FST (look font c)) [] 0
    else if w < lw + ww + FST (look font c) then
      (if NULL line then
         (if NULL word then
            wrap_go font w cs lines line lw [c] (FST (look font c))
          else
            wrap_go font w cs (REVERSE word :: lines) [] 0 [c]
                    (FST (look font c)))
       else
         wrap_go font w cs (REVERSE line :: lines) [] 0 (c :: word)
                 (ww + FST (look font c)))
    else
      wrap_go font w cs lines line lw (c :: word) (ww + FST (look font c)))
End

Definition wrap_def:
  wrap font (w:num) cs = wrap_go font w cs [] [] 0 [] 0
End

Theorem wrap_go_flat:
  ∀cs lines line lw word ww.
    FLAT (wrap_go font w cs lines line lw word ww) =
    FLAT (REVERSE lines) ++ REVERSE line ++ REVERSE word ++ cs
Proof
  Induct >> rw[wrap_go_def, FLAT_APPEND, REVERSE_APPEND] >>
  gvs[NULL_EQ]
QED

(* Breaking into lines loses and invents no character. *)
Theorem wrap_flat:
  FLAT (wrap font w cs) = cs
Proof
  simp[wrap_def, wrap_go_flat]
QED
