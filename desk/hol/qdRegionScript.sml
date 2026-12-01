(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  Regions: QuickDraw's central type, as syntax with two readings.

    rgn_has rg x y     which pixels are in rg (the meaning; also the hit test)
    rgn_row rg y       the spans of scan line y (what the compositor emits)

  Rectangles, ovals, rounded rectangles, polygons (even-odd), runs of
  glyph bitmaps (text is a region, so the framebuffer needs no font), and
  the algebra: union, intersection, difference, translation, doubling.
  Lines are polygons (line_poly: the pen rectangle swept along the segment,
  QuickDraw's model).

  Theorems:
    rgn_row_has      the spans of every scan line are exactly the pixels
    rgn_row_disj     and never overlap
    rgn_box_sound    the bounding box contains the region
*)
Theory qdRegion
Ancestors
  arithmetic list rich_list pair option integer resBase qdRow
Libs
  intLib

Datatype:
  rgn = Empty
      | Rect int int int int              (* left top right bottom, half open *)
      | Oval int int int int
      | RRect int int int int int         (* ... corner radius *)
      | Poly ((int # int) list)           (* vertices; even-odd; closed *)
      | Text int int ((num # bool list list) list)
                                          (* pen x, top y, glyphs: advance, rows *)
      | Union rgn rgn
      | Inter rgn rgn
      | Diff rgn rgn
      | Shift int int rgn
      | Dbl rgn                           (* every pixel becomes 2 by 2 *)
End

(* ---------- leaves ---------- *)

Definition in_box_def:
  in_box (l:int) (t:int) (r:int) (b:int) (x:int) (y:int) ⇔
    l ≤ x ∧ x < r ∧ t ≤ y ∧ y < b
End

(* pixel centres against the inscribed ellipse, in doubled coordinates *)
Definition oval_in_def:
  oval_in (l:int) (t:int) (r:int) (b:int) (x:int) (y:int) ⇔
    let w = isub r l in
    let h = isub b t in
    let u = isub (2 * x + 1) (l + r) in
    let v = isub (2 * y + 1) (t + b) in
      u * u * (h * h) + v * v * (w * w) ≤ w * w * (h * h)
End

(* doubled distance of a pixel centre into the corner zone of one axis *)
Definition edge_d_def:
  edge_d (k:int) (lo:int) (hi:int) (x:int) =
    if x < lo + k then isub (2 * (lo + k)) (2 * x + 1)
    else if isub hi k ≤ x then isub (2 * x + 1) (2 * isub hi k)
    else 0
End

Definition rrect_in_def:
  rrect_in (l:int) (t:int) (r:int) (b:int) (k:int) (x:int) (y:int) ⇔
    let dx = edge_d k l r x in
    let dy = edge_d k t b y in
      dx * dx + dy * dy ≤ 4 * k * k
End

(* does the edge p1 p2 cross the horizontal ray from (x,y) to the right? *)
Definition cross_def:
  cross ((x1:int), (y1:int)) ((x2:int), (y2:int)) (x:int) (y:int) ⇔
    if y1 ≤ y ∧ y < y2 then
      isub x x1 * isub y2 y1 < isub x2 x1 * isub y y1
    else if y2 ≤ y ∧ y < y1 then
      isub x2 x1 * isub y y1 < isub x x1 * isub y2 y1
    else F
End

(* parity of the crossings of the closed path: first vertex f, current p *)
Definition poly_odd_def:
  (poly_odd f p [] x y = cross p f x y) ∧
  (poly_odd f p (q::qs) x y = (cross p q x y ≠ poly_odd f q qs x y))
End

Definition poly_in_def:
  (poly_in [] (x:int) (y:int) = F) ∧
  (poly_in (p::ps) x y = poly_odd p p ps x y)
End

Definition box_add_def:
  box_add ((x:int), (y:int)) ((l:int), (t:int), (r:int), (b:int)) =
    (imin x l, imin y t, imax x r, imax y b)
End

Definition pts_box_def:
  (pts_box [] = ((0:int), (0:int), (0:int), (0:int))) ∧
  (pts_box ((x,y)::ps) = if NULL ps then (x, y, x, y) else box_add (x,y) (pts_box ps))
End

Definition in_box4_def:
  in_box4 ((l:int), (t:int), (r:int), (b:int)) (x:int) (y:int) ⇔ in_box l t r b x y
End

Definition inth_def:
  (inth [] (i:int) = NONE) ∧
  (inth (h::t) i = if i = 0 then SOME h else if i < 0 then NONE else inth t (isub i 1))
End

Definition bit_at_def:
  bit_at rows (x:int) (y:int) ⇔
    case inth rows y of
      NONE => F
    | SOME r => (case inth r x of NONE => F | SOME b => b)
End

(* glyphs side by side from pen position 0; a glyph owns [0, advance) *)
Definition text_has_def:
  (text_has [] (x:int) (y:int) = F) ∧
  (text_has (((adv:num), rows)::gs) x y =
    ((0 ≤ x ∧ x < n2i adv ∧ bit_at rows x y) ∨ text_has gs (isub x (n2i adv)) y))
End

(* ---------- the meaning ---------- *)

Definition rgn_has_def:
  (rgn_has Empty (x:int) (y:int) = F) ∧
  (rgn_has (Rect l t r b) x y = in_box l t r b x y) ∧
  (rgn_has (Oval l t r b) x y = (in_box l t r b x y ∧ oval_in l t r b x y)) ∧
  (rgn_has (RRect l t r b k) x y = (in_box l t r b x y ∧ rrect_in l t r b k x y)) ∧
  (rgn_has (Poly ps) x y = (in_box4 (pts_box ps) x y ∧ poly_in ps x y)) ∧
  (rgn_has (Text tx ty gs) x y = text_has gs (isub x tx) (isub y ty)) ∧
  (rgn_has (Union a b) x y = (rgn_has a x y ∨ rgn_has b x y)) ∧
  (rgn_has (Inter a b) x y = (rgn_has a x y ∧ rgn_has b x y)) ∧
  (rgn_has (Diff a b) x y = (rgn_has a x y ∧ ¬rgn_has b x y)) ∧
  (rgn_has (Shift dx dy a) x y = rgn_has a (isub x dx) (isub y dy)) ∧
  (rgn_has (Dbl a) x y = rgn_has a (idiv x 2) (idiv y 2))
End

(* ---------- scan lines ---------- *)

Definition ilen_def:
  ilen (a:int) (b:int) = if b ≤ a then (0:num) else i2n (isub b a)
End

(* first-order form of qdRow.runs for a region's own predicate *)
Definition scan_def:
  (scan rg (y:int) (x:int) 0 = []) ∧
  (scan rg y x (SUC n) =
    if rgn_has rg x y then cons_run x (scan rg y (x + 1) n) else scan rg y (x + 1) n)
End

Definition glyph_scan_def:
  (glyph_scan rows (y:int) (px:int) (x:int) 0 = []) ∧
  (glyph_scan rows y px x (SUC n) =
    if bit_at rows (isub x px) y then cons_run x (glyph_scan rows y px (x + 1) n)
    else glyph_scan rows y px (x + 1) n)
End

Definition text_row_def:
  (text_row [] (px:int) (y:int) = []) ∧
  (text_row (((adv:num), rows)::gs) px y =
    glyph_scan rows y px px adv ++ text_row gs (px + n2i adv) y)
End

Definition box_row_def:
  box_row rg ((l:int), (t:int), (r:int), (b:int)) (y:int) =
    if t ≤ y ∧ y < b then scan rg y l (ilen l r) else []
End

Definition rgn_row_def:
  (rgn_row Empty (y:int) = []) ∧
  (rgn_row (Rect l t r b) y = (if t ≤ y ∧ y < b ∧ l < r then [(l, r)] else [])) ∧
  (rgn_row (Oval l t r b) y = box_row (Oval l t r b) (l, t, r, b) y) ∧
  (rgn_row (RRect l t r b k) y = box_row (RRect l t r b k) (l, t, r, b) y) ∧
  (rgn_row (Poly ps) y = box_row (Poly ps) (pts_box ps) y) ∧
  (rgn_row (Text tx ty gs) y = text_row gs tx (isub y ty)) ∧
  (rgn_row (Union a b) y = row_union (rgn_row a y) (rgn_row b y)) ∧
  (rgn_row (Inter a b) y = row_inter (rgn_row a y) (rgn_row b y)) ∧
  (rgn_row (Diff a b) y = row_diff (rgn_row a y) (rgn_row b y)) ∧
  (rgn_row (Shift dx dy a) y = row_shift dx (rgn_row a (isub y dy))) ∧
  (rgn_row (Dbl a) y = row_dbl (rgn_row a (idiv y 2)))
End

Theorem scan_runs:
  ∀n rg y x. scan rg y x n = runs (λx. rgn_has rg x y) x n
Proof
  Induct >> simp[scan_def, runs_def]
QED

Theorem glyph_scan_runs:
  ∀n rows y px x.
    glyph_scan rows y px x n = runs (λx. bit_at rows (x - px) y) x n
Proof
  Induct >> simp[glyph_scan_def, runs_def]
QED

Theorem ilen_bound:
  l ≤ x ∧ x < r ⇒ x < l + &(ilen l r)
Proof
  rw[ilen_def]
  >- (rpt (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  `&Num (r - l) = r - l` by
    (simp[integerTheory.INT_OF_NUM] >> rpt (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem box_row_has:
  (∀x. rgn_has rg x y ⇒ in_box4 bx x y) ⇒
  (row_has (box_row rg bx y) x ⇔ rgn_has rg x y)
Proof
  PairCases_on `bx` >>
  rw[box_row_def, row_has_def, scan_runs, runs_has, in_box4_def, in_box_def] >>
  metis_tac[ilen_bound]
QED

Theorem text_arith[local]:
  (px ≤ x ∧ x < px + a ⇔ 0 ≤ x - px ∧ x - px < a) ∧
  (x - (px + a) = x - px - a) ∧ (0 ≤ x - a ∧ 0 ≤ a ⇒ 0 ≤ x) ∧
  (0 ≤ x - px ⇒ px ≤ x) ∧ (px + a ≤ x ∧ x - px < a ⇒ F)
Proof
  intLib.ARITH_TAC
QED

Theorem text_row_has:
  ∀gs px y x. row_has (text_row gs px y) x ⇔ text_has gs (x - px) y
Proof
  Induct >> simp[text_row_def, text_has_def, row_has_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[text_row_def, text_has_def, glyph_scan_runs, runs_has, text_arith] >>
  metis_tac[]
QED

Theorem text_has_pos:
  ∀gs x y. text_has gs x y ⇒ 0 ≤ x
Proof
  Induct >> simp[text_has_def] >> rpt gen_tac >> PairCases_on `h` >>
  rw[text_has_def] >> res_tac >>
  `0 ≤ (&h0):int` by simp[] >> metis_tac[text_arith]
QED

Theorem text_row_disj:
  ∀gs px y. row_disj (text_row gs px y)
Proof
  Induct >> simp[text_row_def, row_disj_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[text_row_def, row_disj_append, glyph_scan_runs, runs_disj, runs_has,
       text_row_has] >>
  rw[] >> CCONTR_TAC >> gvs[] >> imp_res_tac text_has_pos >>
  metis_tac[text_arith]
QED

(* The spans of every scan line are exactly the region's pixels. *)
Theorem rgn_row_has:
  ∀rg y x. row_has (rgn_row rg y) x ⇔ rgn_has rg x y
Proof
  Induct >>
  simp[rgn_row_def, rgn_has_def, row_has_def, row_union_has, row_inter_has,
       row_diff_has, row_shift_has, row_dbl_has, text_row_has]
  >- (rw[row_has_def, in_span_def, in_box_def] >> metis_tac[integerTheory.INT_LET_TRANS])
  >- (rpt gen_tac >> irule box_row_has >> simp[rgn_has_def, in_box4_def])
  >- (rpt gen_tac >> irule box_row_has >> simp[rgn_has_def, in_box4_def])
  >- (rpt gen_tac >> irule box_row_has >> simp[rgn_has_def])
QED

Theorem box_row_disj:
  row_disj (box_row rg bx y)
Proof
  PairCases_on `bx` >> rw[box_row_def, row_disj_def, scan_runs, runs_disj]
QED

(* ... and never overlap. *)
Theorem rgn_row_disj:
  ∀rg y. row_disj (rgn_row rg y)
Proof
  Induct >>
  simp[rgn_row_def, row_disj_def, box_row_disj, text_row_disj, row_union_disj,
       row_inter_disj, row_diff_disj, row_shift_disj, row_dbl_disj] >>
  rw[row_disj_def, row_has_def]
QED

(* ---------- bounding boxes ---------- *)

Definition text_adv_def:
  (text_adv [] = (0:num)) ∧
  (text_adv (((adv:num), rows)::gs) = adv + text_adv gs)
End

Definition text_ht_def:
  (text_ht [] = (0:num)) ∧
  (text_ht (((adv:num), (rows : bool list list))::gs) = MAX (LENGTH rows) (text_ht gs))
End

Definition box_hull_def:
  box_hull ((l1:int), (t1:int), (r1:int), (b1:int)) ((l2:int), (t2:int), (r2:int), (b2:int)) =
    (imin l1 l2, imin t1 t2, imax r1 r2, imax b1 b2)
End

Definition box_meet_def:
  box_meet ((l1:int), (t1:int), (r1:int), (b1:int)) ((l2:int), (t2:int), (r2:int), (b2:int)) =
    (imax l1 l2, imax t1 t2, imin r1 r2, imin b1 b2)
End

Definition box_shift_def:
  box_shift (dx:int) (dy:int) ((l:int), (t:int), (r:int), (b:int)) =
    (l + dx, t + dy, r + dx, b + dy)
End

Definition box_dbl_def:
  box_dbl ((l:int), (t:int), (r:int), (b:int)) = (2 * l, 2 * t, 2 * r, 2 * b)
End

Definition rgn_box_def:
  (rgn_box Empty = ((0:int), (0:int), (0:int), (0:int))) ∧
  (rgn_box (Rect l t r b) = (l, t, r, b)) ∧
  (rgn_box (Oval l t r b) = (l, t, r, b)) ∧
  (rgn_box (RRect l t r b k) = (l, t, r, b)) ∧
  (rgn_box (Poly ps) = pts_box ps) ∧
  (rgn_box (Text tx ty gs) = (tx, ty, tx + n2i (text_adv gs), ty + n2i (text_ht gs))) ∧
  (rgn_box (Union a b) = box_hull (rgn_box a) (rgn_box b)) ∧
  (rgn_box (Inter a b) = box_meet (rgn_box a) (rgn_box b)) ∧
  (rgn_box (Diff a b) = rgn_box a) ∧
  (rgn_box (Shift dx dy a) = box_shift dx dy (rgn_box a)) ∧
  (rgn_box (Dbl a) = box_dbl (rgn_box a))
End

Theorem inth_bound:
  ∀l i v. inth l i = SOME v ⇒ 0 ≤ i ∧ i < &LENGTH l
Proof
  Induct >> simp[inth_def] >> rpt gen_tac >> rw[] >> res_tac >>
  gvs[integerTheory.INT] >> rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem text_has_box:
  ∀gs x y. text_has gs x y ⇒ x < &text_adv gs ∧ 0 ≤ y ∧ y < &text_ht gs
Proof
  Induct >> simp[text_has_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[text_has_def, text_adv_def, text_ht_def, bit_at_def] >>
  strip_tac >> gvs[AllCaseEqs()] >> imp_res_tac inth_bound >> res_tac >>
  gvs[GSYM integerTheory.INT_ADD, integerTheory.INT_MAX, MAX_DEF] >> rw[] >>
  rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem box_arith[local]:
  (l1 ≤ x ∧ x < r1 ⇒ imin l1 l2 ≤ x ∧ x < imax r1 r2) ∧
  (l2 ≤ x ∧ x < r2 ⇒ imin l1 l2 ≤ x ∧ x < imax r1 r2) ∧
  (l1 ≤ x ∧ x < r1 ∧ l2 ≤ x ∧ x < r2 ⇒ imax l1 l2 ≤ x ∧ x < imin r1 r2) ∧
  (l1 ≤ x - d ∧ x - d < r1 ⇒ l1 + d ≤ x ∧ x < r1 + d) ∧
  (l1 ≤ x / 2 ∧ x / 2 < r1 ⇒ 2 * l1 ≤ x ∧ x < 2 * r1) ∧
  (0 ≤ x - l1 ∧ x - l1 < r1 ⇒ l1 ≤ x ∧ x < l1 + r1)
Proof
  simp[imax_def, imin_def] >> intLib.ARITH_TAC
QED

(* The bounding box contains the region. *)
Theorem rgn_box_sound:
  ∀rg x y. rgn_has rg x y ⇒ in_box4 (rgn_box rg) x y
Proof
  Induct >> simp[rgn_has_def, rgn_box_def, in_box4_def] >> rpt gen_tac
  >- (strip_tac >> imp_res_tac text_has_pos >> imp_res_tac text_has_box >>
      simp[in_box_def] >> metis_tac[box_arith])
  >- (strip_tac >> res_tac >>
      Cases_on `rgn_box rg` >> Cases_on `rgn_box rg'` >>
      PairCases_on `r` >> PairCases_on `r'` >>
      gvs[box_hull_def, in_box4_def, in_box_def] >> metis_tac[box_arith])
  >- (strip_tac >> res_tac >>
      Cases_on `rgn_box rg` >> Cases_on `rgn_box rg'` >>
      PairCases_on `r` >> PairCases_on `r'` >>
      gvs[box_meet_def, in_box4_def, in_box_def] >> metis_tac[box_arith])
  >- (strip_tac >> res_tac >>
      Cases_on `rgn_box rg` >> PairCases_on `r` >>
      gvs[box_shift_def, in_box4_def, in_box_def] >> metis_tac[box_arith])
  >- (strip_tac >> res_tac >>
      Cases_on `rgn_box rg` >> PairCases_on `r` >>
      gvs[box_dbl_def, in_box4_def, in_box_def] >> metis_tac[box_arith])
QED

(* ---------- lines and frames, as regions ---------- *)

(* the pen rectangle pw by ph, hanging below and right of the point, swept
   from (x0,y0) to (x1,y1): a hexagon *)
Definition line_poly_def:
  line_poly (x0:int) (y0:int) (x1:int) (y1:int) (pw:int) (ph:int) =
    if x1 < x0 then
      (if y1 < y0 then
         Poly [(x1,y1); (x1 + pw,y1); (x0 + pw,y0); (x0 + pw,y0 + ph);
               (x0,y0 + ph); (x1,y1 + ph)]
       else
         Poly [(x1,y1); (x0,y0); (x0 + pw,y0); (x0 + pw,y0 + ph);
               (x1 + pw,y1 + ph); (x1,y1 + ph)])
    else
      (if y1 < y0 then
         Poly [(x0,y0); (x1,y1); (x1 + pw,y1); (x1 + pw,y1 + ph);
               (x0 + pw,y0 + ph); (x0,y0 + ph)]
       else
         Poly [(x0,y0); (x0 + pw,y0); (x1 + pw,y1); (x1 + pw,y1 + ph);
               (x1,y1 + ph); (x0,y0 + ph)])
End

(* the outline of a rectangle, oval or rounded rectangle, pen inside *)
Definition frame_rect_def:
  frame_rect (l:int) (t:int) (r:int) (b:int) (p:int) =
    Diff (Rect l t r b) (Rect (l + p) (t + p) (isub r p) (isub b p))
End

Definition frame_oval_def:
  frame_oval (l:int) (t:int) (r:int) (b:int) (p:int) =
    Diff (Oval l t r b) (Oval (l + p) (t + p) (isub r p) (isub b p))
End

Definition frame_rrect_def:
  frame_rrect (l:int) (t:int) (r:int) (b:int) (k:int) (p:int) =
    Diff (RRect l t r b k)
         (RRect (l + p) (t + p) (isub r p) (isub b p) (imax 0 (isub k p)))
End
