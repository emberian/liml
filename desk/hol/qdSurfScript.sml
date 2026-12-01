(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  The pixel compositor over a tree of surfaces, its hit test and its damage.
  This is deep/hol/display (compose_visible, redraw_compose,
  press_reaches_visible) and deep/hol/living (living_frame, living_press)
  taken from a flat list of character-cell rectangles to a tree of surfaces
  with regions, pictures and transfer modes, at pixel resolution.  The shape
  of the argument is the same: a top-down specification, a painter that
  paints bottom-up, damage as the boxes of what changed.

  A surface has an id, a position in its parent, a shape (a region, in its
  own coordinates), a picture, and children.  The tree is first child, next
  sibling: `Node id ox oy shape pic kids next`, where `kids` is the topmost
  child and `next` is the sibling below this one.

    forest_at t x y c    THE SPECIFICATION.  The colour at (x,y) over
                         background c: siblings below first; then, inside
                         this surface's shape only, its picture and then its
                         children over it.  Children are clipped to every
                         ancestor's shape because the test comes first.

  Theorems:
    flat_painter     the tree flattened to layers, bottom first, each with
                     the intersection of its ancestors' shapes as its clip,
                     means the same as the tree
    compose_painter  T-FRAME, full redraw: the spans of a whole frame,
                     applied by the device to ANY buffer, give the
                     specification at every pixel of the screen and touch
                     nothing outside it
    cstep_frame      T-FRAME, damage: the compositor's step from the layers
                     of the last frame to a new tree emits spans which,
                     applied to the last frame, give the specification of
                     the new tree at every pixel: damage-driven redraw
                     equals full redraw
    hit_inverse      hit-testing is the inverse of compositing: if every
                     surface painted its shape with its own id, the id on
                     the screen at a pixel would be the one the hit test
                     returns there
    hit_none         where the hit test finds nothing, nothing was painted
    press_exact      T-PRESS: a press goes to the holder the board lists for
                     the surface that owns the pixel, and in author mode to
                     the inspector and to nobody else
*)
Theory qdSurf
Ancestors
  arithmetic list rich_list pair option integer resBase qdRow qdRegion qdPict
Libs
  intLib

Datatype:
  surf = Leaf
       | Node num int int rgn ((rgn # paint # mode) list) surf surf
End

(* ---------- the specification ---------- *)

Definition forest_at_def:
  (forest_at Leaf (x:int) (y:int) (c:num) = c) ∧
  (forest_at (Node i ox oy sh pic kids next) x y c =
    if rgn_has sh (isub x ox) (isub y oy) then
      forest_at kids (isub x ox) (isub y oy)
        (pic_at pic (isub x ox) (isub y oy) (forest_at next x y c))
    else forest_at next x y c)
End

(* ---------- layers ---------- *)

(* a layer: id, clip (absolute), picture (absolute) *)
Definition flat_def:
  (flat Leaf cl (dx:int) (dy:int) = []) ∧
  (flat (Node i ox oy sh pic kids next) cl dx dy =
    flat next cl dx dy ++
    (i, Inter cl (Shift (dx + ox) (dy + oy) sh), pic_shift (dx + ox) (dy + oy) pic)
      :: flat kids (Inter cl (Shift (dx + ox) (dy + oy) sh)) (dx + ox) (dy + oy))
End

Definition layer_at_def:
  layer_at ((i:num), cl, pic) (x:int) (y:int) (c:num) =
    if rgn_has cl x y then pic_at pic x y c else c
End

Definition layers_at_def:
  (layers_at [] (x:int) (y:int) (c:num) = c) ∧
  (layers_at (l::ls) x y c = layers_at ls x y (layer_at l x y c))
End

Theorem layers_at_append:
  ∀a b x y c. layers_at (a ++ b) x y c = layers_at b x y (layers_at a x y c)
Proof
  Induct >> simp[layers_at_def]
QED

(* Flattening keeps the meaning. *)
Theorem flat_painter:
  ∀t cl dx dy x y c.
    layers_at (flat t cl dx dy) x y c =
      if rgn_has cl x y then forest_at t (x - dx) (y - dy) c else c
Proof
  Induct >>
  simp[flat_def, forest_at_def, layers_at_def, layers_at_append, layer_at_def,
       rgn_has_def, pic_shift_at, sub_arith] >>
  rw[] >> gvs[]
QED

(* ---------- spans of a frame ---------- *)

(* n scan lines of one filled region from y, between columns l and r *)
Definition op_band_def:
  (op_band rg pt m ((l:int), (r:int)) (y:int) 0 = []) ∧
  (op_band rg pt m (l, r) y (SUC n) =
     row_spans y pt m (clip_row (l, r) (rgn_row rg y)) ++
     op_band rg pt m (l, r) (y + 1) n)
End

(* one operation of a layer inside a rectangle of the screen: only the scan
   lines its bounding box shares with the rectangle are visited *)
Definition op_rect_spans_def:
  op_rect_spans cl ((l:int), (t:int), (r:int), (b:int)) (rg, pt, m) =
    case rgn_box rg of
      (bl, bt, br, bb) =>
        op_band (Inter cl rg) pt m (l, r) (imax t bt)
                (ilen (imax t bt) (imin b bb))
End

Definition pic_rect_spans_def:
  (pic_rect_spans cl rc [] = []) ∧
  (pic_rect_spans cl rc (op::pic) =
     op_rect_spans cl rc op ++ pic_rect_spans cl rc pic)
End

Definition layers_rect_spans_def:
  (layers_rect_spans rc [] = []) ∧
  (layers_rect_spans rc (((i:num), cl, pic)::ls) =
     pic_rect_spans cl rc pic ++ layers_rect_spans rc ls)
End

(* a rectangle of the screen: the background, then every layer, bottom first *)
Definition rect_spans_def:
  rect_spans (bg:num) ls ((l:int), (t:int), (r:int), (b:int)) =
    op_band (Rect l t r b) (Solid bg) Copy (l, r) t (ilen t b) ++
    layers_rect_spans (l, t, r, b) ls
End

Definition redraw_def:
  (redraw (bg:num) ls [] = []) ∧
  (redraw bg ls (rc::rcs) = rect_spans bg ls rc ++ redraw bg ls rcs)
End

Definition in_rects_def:
  (in_rects [] (x:int) (y:int) = F) ∧
  (in_rects (rc::rcs) x y = (in_box4 rc x y ∨ in_rects rcs x y))
End

Theorem i2n_pos:
  0 ≤ i ⇒ &(i2n i) = i
Proof
  rw[resBaseTheory.i2n_def] >>
  `ABS i = i` by (simp[integerTheory.INT_ABS] >> rpt (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  simp[integerTheory.INT_OF_NUM]
QED

Theorem ilen_exact:
  a ≤ y ⇒ (y < a + &(ilen a b) ⇔ y < b)
Proof
  rw[ilen_def]
  >- (rpt (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  `&(i2n (b - a)) = b - a` by
    (irule i2n_pos >> rpt (pop_assum mp_tac) >> intLib.ARITH_TAC) >>
  rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem frame_arith[local]:
  ¬(y0 ≤ y ∧ y < y0 + 0) ∧
  (y0 ≤ y ∧ y < y0 + (&n + 1) ⇔ y = y0 ∨ (y0 + 1 ≤ y ∧ y < y0 + 1 + &n)) ∧
  ¬(y0 + 1 ≤ y0) ∧ (y0 + 1 - 0 = y0 + 1) ∧
  (imax t bt ≤ y ⇔ t ≤ y ∧ bt ≤ y) ∧ (y < imin b bb ⇔ y < b ∧ y < bb)
Proof
  simp[imax_def, imin_def] >> intLib.ARITH_TAC
QED

Theorem op_band_app:
  ∀n y0 fb.
    spans_app (op_band rg pt m (l,r) y0 n) fb x y =
      if y0 ≤ y ∧ y < y0 + &n ∧ l ≤ x ∧ x < r ∧ rgn_has rg x y
      then xfer m (paint_at pt x y) (fb x y) else fb x y
Proof
  Induct >> simp[op_band_def, spans_app_def, spans_app_append, frame_arith] >>
  rpt gen_tac >>
  `row_disj (clip_row (l,r) (rgn_row rg y0))` by simp[clip_row_disj, rgn_row_disj] >>
  simp[row_spans_app, clip_row_has, rgn_row_has, in_span_def, integerTheory.INT] >>
  Cases_on `y = y0` >> gvs[frame_arith] >> rw[] >> gvs[frame_arith] >>
  metis_tac[frame_arith]
QED

Theorem op_rect_spans_app:
  spans_app (op_rect_spans cl rc op) fb x y =
    if in_box4 rc x y ∧ rgn_has cl x y then op_at op x y (fb x y) else fb x y
Proof
  PairCases_on `rc` >> PairCases_on `op` >>
  Cases_on `rgn_box op0` >> PairCases_on `r` >>
  simp[op_rect_spans_def, op_band_app, rgn_has_def, op_at_def, in_box4_def,
       in_box_def] >>
  Cases_on `rgn_has op0 x y` >> simp[] >>
  drule rgn_box_sound >> simp[in_box4_def, in_box_def] >> strip_tac >>
  `imax rc1 r0 ≤ y ⇔ rc1 ≤ y` by simp[frame_arith] >>
  Cases_on `rc1 ≤ y` >> gvs[] >>
  `imax rc1 r0 ≤ y` by simp[frame_arith] >>
  drule ilen_exact >> simp[frame_arith] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem pic_rect_spans_app:
  ∀pic fb.
    spans_app (pic_rect_spans cl rc pic) fb x y =
      if in_box4 rc x y ∧ rgn_has cl x y then pic_at pic x y (fb x y) else fb x y
Proof
  Induct >>
  simp[pic_rect_spans_def, pic_at_def, spans_app_def, spans_app_append,
       op_rect_spans_app] >>
  rw[]
QED

Theorem layers_rect_spans_app:
  ∀ls fb.
    spans_app (layers_rect_spans rc ls) fb x y =
      if in_box4 rc x y then layers_at ls x y (fb x y) else fb x y
Proof
  Induct >> simp[layers_rect_spans_def, layers_at_def, spans_app_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[layers_rect_spans_def, layers_at_def, layer_at_def, spans_app_append,
       pic_rect_spans_app] >>
  rw[] >> gvs[]
QED

Theorem rect_spans_app:
  spans_app (rect_spans bg ls rc) fb x y =
    if in_box4 rc x y then layers_at ls x y bg else fb x y
Proof
  PairCases_on `rc` >>
  simp[rect_spans_def, spans_app_append, layers_rect_spans_app, op_band_app,
       rgn_has_def, in_box4_def, in_box_def, xfer_def, paint_at_def] >>
  rw[] >> gvs[] >> metis_tac[ilen_exact]
QED

Theorem redraw_app:
  ∀rcs fb.
    spans_app (redraw bg ls rcs) fb x y =
      if in_rects rcs x y then layers_at ls x y bg else fb x y
Proof
  Induct >>
  simp[redraw_def, in_rects_def, spans_app_def, spans_app_append, rect_spans_app] >>
  rw[] >> gvs[]
QED

(* ---------- T-FRAME, full redraw ---------- *)

Definition screen_layers_def:
  screen_layers (w:int) (h:int) t = flat t (Rect 0 0 w h) 0 0
End

Definition compose_def:
  compose (w:int) (h:int) (bg:num) t =
    rect_spans bg (screen_layers w h t) (0, 0, w, h)
End

Theorem compose_painter:
  spans_app (compose w h bg t) fb x y =
    if in_box 0 0 w h x y then forest_at t x y bg else fb x y
Proof
  simp[compose_def, screen_layers_def, rect_spans_app, in_box4_def, flat_painter,
       rgn_has_def] >>
  rw[]
QED

(* ---------- damage ---------- *)

Definition lmem_def:
  (lmem l [] = F) ∧
  (lmem l (h::t) = (l = h ∨ lmem l t))
End

(* the layers of xs that are also in ys, in the order of xs; and the rest *)
Definition keep_def:
  (keep ys [] = []) ∧
  (keep ys (x::xs) = if lmem x ys then x :: keep ys xs else keep ys xs)
End

Definition gone_def:
  (gone ys [] = []) ∧
  (gone ys (x::xs) = if lmem x ys then gone ys xs else x :: gone ys xs)
End

Definition boxes_def:
  (boxes [] = []) ∧
  (boxes (((i:num), cl, (pic : (rgn # paint # mode) list))::ls) = rgn_box cl :: boxes ls)
End

(* Outside these rectangles the two lists of layers look the same.  A layer
   that is not in both lists unchanged damages the box of its clip (its old
   one and its new one when it moved or was redrawn).  If the unchanged
   layers are not in the same order the whole screen is damaged. *)
Definition damage_def:
  damage scr old new =
    if keep new old = keep old new
    then boxes (gone new old) ++ boxes (gone old new)
    else [scr]
End

Definition clip_rects_def:
  (clip_rects scr [] = []) ∧
  (clip_rects scr (rc::rcs) = box_meet rc scr :: clip_rects scr rcs)
End

Theorem lmem_MEM:
  ∀ys l. lmem l ys ⇔ MEM l ys
Proof
  Induct >> simp[lmem_def]
QED

Theorem in_rects_append:
  ∀a b x y. in_rects (a ++ b) x y ⇔ in_rects a x y ∨ in_rects b x y
Proof
  Induct >> simp[in_rects_def] >> metis_tac[]
QED

Theorem keep_at:
  ∀xs c. (∀l. MEM l xs ∧ ¬MEM l ys ⇒ ¬rgn_has (FST (SND l)) x y) ⇒
         layers_at (keep ys xs) x y c = layers_at xs x y c
Proof
  Induct >> simp[keep_def, layers_at_def, lmem_MEM] >> rw[] >> gvs[] >>
  first_x_assum (qspec_then `h` mp_tac) >> simp[] >>
  PairCases_on `h` >> simp[layer_at_def]
QED

Theorem gone_boxes:
  ∀xs. ¬in_rects (boxes (gone ys xs)) x y ⇒
       ∀l. MEM l xs ∧ ¬MEM l ys ⇒ ¬rgn_has (FST (SND l)) x y
Proof
  Induct >> simp[gone_def, lmem_MEM] >> rpt gen_tac >>
  PairCases_on `h` >> rw[boxes_def, in_rects_def] >> gvs[] >>
  metis_tac[rgn_box_sound]
QED

Theorem damage_sound:
  in_box4 scr x y ∧ ¬in_rects (damage scr old new) x y ⇒
  layers_at old x y c = layers_at new x y c
Proof
  rw[damage_def, in_rects_def, in_rects_append] >>
  imp_res_tac gone_boxes >>
  `layers_at (keep new old) x y c = layers_at old x y c` by
    (irule keep_at >> metis_tac[]) >>
  `layers_at (keep old new) x y c = layers_at new x y c` by
    (irule keep_at >> metis_tac[]) >>
  metis_tac[]
QED

Theorem meet_arith[local]:
  (imax l1 l2 ≤ x ∧ x < imin r1 r2 ⇔ (l1 ≤ x ∧ x < r1) ∧ l2 ≤ x ∧ x < r2)
Proof
  simp[imax_def, imin_def] >> intLib.ARITH_TAC
QED

Theorem in_rects_clip:
  ∀rcs. in_rects (clip_rects scr rcs) x y ⇔ in_rects rcs x y ∧ in_box4 scr x y
Proof
  Induct >> simp[clip_rects_def, in_rects_def] >> rpt gen_tac >>
  PairCases_on `h` >> PairCases_on `scr` >>
  gvs[clip_rects_def, in_rects_def, box_meet_def, in_box4_def, in_box_def,
      meet_arith] >>
  metis_tac[]
QED

(* ---------- T-FRAME, damage-driven ---------- *)

(* the buffer shows the layers on the screen (specification only: Define) *)
val frame_ok_def = Define ‘
  frame_ok (w:int) (h:int) (bg:num) ls fb ⇔
    ∀x y. in_box 0 0 w h x y ⇒ fb x y = layers_at ls x y bg’;

(* The compositor's step: the state it keeps is the layers of the last
   frame; given a new tree it returns the new layers and the spans. *)
Definition cstep_def:
  cstep (w:int) (h:int) (bg:num) old t =
    (screen_layers w h t,
     redraw bg (screen_layers w h t)
       (clip_rects (0, 0, w, h) (damage (0, 0, w, h) old (screen_layers w h t))))
End

(* Damage-driven redraw equals full redraw, at every pixel, and the device
   is asked to touch nothing off the screen. *)
Theorem cstep_frame:
  frame_ok w h bg old fb ∧ cstep w h bg old t = (ls, ss) ⇒
  frame_ok w h bg ls (spans_app ss fb) ∧
  (∀x y. in_box 0 0 w h x y ⇒
         spans_app ss fb x y = forest_at t x y bg ∧
         spans_app ss fb x y = spans_app (compose w h bg t) fb0 x y) ∧
  (∀x y. ¬in_box 0 0 w h x y ⇒ spans_app ss fb x y = fb x y)
Proof
  simp[cstep_def] >> strip_tac >> gvs[] >>
  `∀x y. in_box 0 0 w h x y ⇒
         spans_app (redraw bg (screen_layers w h t)
           (clip_rects (0,0,w,h) (damage (0,0,w,h) old (screen_layers w h t))))
           fb x y = layers_at (screen_layers w h t) x y bg` by
    (rw[redraw_app, in_rects_clip, in_box4_def] >>
     gvs[frame_ok_def] >> irule damage_sound >>
     qexists_tac `(0,0,w,h)` >> simp[in_box4_def]) >>
  simp[frame_ok_def, compose_painter] >>
  simp[redraw_app, in_rects_clip, in_box4_def] >>
  rw[] >> gvs[] >>
  simp[screen_layers_def, flat_painter, rgn_has_def] >>
  gvs[screen_layers_def, flat_painter, rgn_has_def]
QED

(* ---------- hit testing ---------- *)

(* the innermost surface whose shape (and every ancestor's) contains the
   point, with the point in that surface's own coordinates *)
Definition hit_def:
  (hit Leaf (x:int) (y:int) = NONE) ∧
  (hit (Node i ox oy sh pic kids next) x y =
    if rgn_has sh (isub x ox) (isub y oy) then
      (case hit kids (isub x ox) (isub y oy) of
         SOME h => SOME h
       | NONE => SOME (i, isub x ox, isub y oy))
    else hit next x y)
End

(* every surface paints its whole shape with its own id *)
Definition tagged_def:
  (tagged Leaf = Leaf) ∧
  (tagged (Node i ox oy sh pic kids next) =
    Node i ox oy sh [(sh, Solid i, Copy)] (tagged kids) (tagged next))
End

(* Hit-testing is the inverse of compositing, at pixel resolution. *)
Theorem hit_inverse:
  ∀t x y c.
    forest_at (tagged t) x y c =
      case hit t x y of SOME (i, lx, ly) => i | NONE => c
Proof
  Induct >>
  simp[tagged_def, forest_at_def, hit_def, pic_at_def, op_at_def, xfer_def,
       paint_at_def] >>
  rw[] >> rpt (CASE_TAC >> gvs[])
QED

(* Where the hit test finds nothing, no surface painted. *)
Theorem hit_none:
  ∀t x y c. hit t x y = NONE ⇒ forest_at t x y c = c
Proof
  Induct >> simp[forest_at_def, hit_def] >> rw[] >> gvs[AllCaseEqs()]
QED

(* The picture of a surface is seen only inside its hit region: a surface
   the hit test cannot reach at a pixel, nor any of its descendants, does
   not colour that pixel.  Stated for the root's siblings below. *)
Theorem hit_shape:
  ¬rgn_has sh (x - ox) (y - oy) ⇒
  forest_at (Node i ox oy sh pic kids next) x y c = forest_at next x y c ∧
  hit (Node i ox oy sh pic kids next) x y = hit next x y
Proof
  simp[forest_at_def, hit_def]
QED

(* ---------- T-PRESS ---------- *)

Definition route_def:
  (route [] (i:num) = NONE) ∧
  (route ((j, r)::rs) i = if i = j then SOME r else route rs i)
End

(* where a press at (x,y) is sent: the holder the board lists for the
   surface, with the point in the surface's coordinates; with the author
   key down, to the inspector, and not to the holder *)
Definition press_def:
  press board insp author t (x:int) (y:int) =
    case hit t x y of
      NONE => NONE
    | SOME (i, lx, ly) =>
        if author then SOME (insp, i, lx, ly)
        else (case route board i of
                NONE => NONE
              | SOME r => SOME (r, i, lx, ly))
End

Theorem press_exact:
  (press board insp F t x y = SOME (r, i, lx, ly) ⇔
   hit t x y = SOME (i, lx, ly) ∧ route board i = SOME r) ∧
  (press board insp T t x y = SOME (r, i, lx, ly) ⇔
   hit t x y = SOME (i, lx, ly) ∧ r = insp) ∧
  (press board insp a t x y = SOME (r, i, lx, ly) ⇒
   forest_at (tagged t) x y c = i)
Proof
  simp[press_def, hit_inverse] >> rpt conj_tac >>
  rpt (CASE_TAC >> gvs[]) >> metis_tac[]
QED

(* ---------- offscreen buffers ---------- *)

Definition render_row_def:
  (render_row ls (bg:num) (y:int) (x:int) 0 = []) ∧
  (render_row ls bg y x (SUC n) = layers_at ls x y bg :: render_row ls bg y (x + 1) n)
End

Definition render_rows_def:
  (render_rows ls (bg:num) (w:num) (y:int) 0 = []) ∧
  (render_rows ls bg w y (SUC n) = render_row ls bg y 0 w :: render_rows ls bg w (y + 1) n)
End

(* a picture drawn into a buffer of its own, usable as an Img paint *)
Definition render_def:
  render (w:num) (h:num) (bg:num) ls = render_rows ls bg w 0 h
End

Theorem inth_arith[local]:
  (i ≠ 0 ∧ ¬(i < 0) ∧ i < &n + 1 ⇒ 0 ≤ i - 1 ∧ i - 1 < &n) ∧
  (x + 1 + (i - 1) = x + i) ∧ ¬(0 ≤ i ∧ i < 0) ∧
  (0 ≤ i - 1 ∧ i - 1 < &n ⇒ 0 ≤ i ∧ i < &n + 1) ∧ (0:int) < &n + 1
Proof
  intLib.ARITH_TAC
QED

Theorem inth_render_row:
  ∀n x i. inth (render_row ls bg y x n) i =
          if 0 ≤ i ∧ i < &n then SOME (layers_at ls (x + i) y bg) else NONE
Proof
  Induct >> simp[render_row_def, inth_def, inth_arith, integerTheory.INT] >>
  rw[] >> gvs[inth_arith] >> metis_tac[inth_arith]
QED

Theorem inth_render_rows:
  ∀n y i. inth (render_rows ls bg w y n) i =
          if 0 ≤ i ∧ i < &n then SOME (render_row ls bg (y + i) 0 w) else NONE
Proof
  Induct >> simp[render_rows_def, inth_def, inth_arith, integerTheory.INT] >>
  rw[] >> gvs[inth_arith] >> metis_tac[inth_arith]
QED

(* An offscreen buffer holds the picture. *)
Theorem render_img:
  0 ≤ x ∧ x < &w ∧ 0 ≤ y ∧ y < &h ⇒
  paint_at (Img 0 0 (render w h bg ls)) x y = layers_at ls x y bg
Proof
  simp[paint_at_def, render_def, inth_render_rows, inth_render_row]
QED
