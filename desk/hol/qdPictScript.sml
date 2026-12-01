(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  Pictures as data, and the framebuffer device's contract.

  A picture is a list of operations: fill a region with a paint in a
  transfer mode.  Text, lines, frames, icons and images are all this one
  operation (qdRegion makes the regions).  pic_at is what a picture means,
  pixel by pixel.  pic_spans is what the compositor sends the device.

  The device's contract is span_app / spans_app: the only thing the Rust
  framebuffer is trusted to do.  It decides nothing: no clipping against
  windows, no ordering, no glyph shapes.

  Theorem:
    pic_spans_app    applying the spans emitted for one scan line of a
                     picture, restricted to a damage row, changes exactly
                     the damaged pixels of that line to the picture's
                     meaning over what was there
*)
Theory qdPict
Ancestors
  arithmetic list rich_list pair option integer resBase qdRow qdRegion
Libs
  intLib

Datatype:
  paint = Solid num                                (* 0xRRGGBB *)
        | Pat (bool list list) num num int int     (* 8x8 rows, fg, bg, anchor *)
        | Img int int (num list list)              (* origin, rows of pixels *)
End

Datatype:
  mode = Copy | Or | Xor | Bic | Blend num
End

(* ---------- transfer modes on 24-bit colour (0 is black) ---------- *)

Definition bit1_def:
  bit1 (k:num) p q ⇔ if k = 0 then p ∧ q else if k = 1 then p ∨ q else p ≠ q
End

Definition bits_def:
  (bits (k:num) (a:num) (b:num) 0 = (0:num)) ∧
  (bits k a b (SUC n) =
    (if bit1 k (a MOD 2 = 1) (b MOD 2 = 1) then 1 else 0) + 2 * bits k (a DIV 2) (b DIV 2) n)
End

Definition mix_def:
  mix (a:num) (s:num) (d:num) = (s * a + d * nsub 255 a) DIV 255
End

Definition chan_def:
  chan (c:num) (i:num) =
    if i = 0 then c MOD 256
    else if i = 1 then (c DIV 256) MOD 256 else (c DIV 65536) MOD 256
End

Definition xfer_def:
  (xfer Copy (s:num) (d:num) = s) ∧
  (* Or: ink, a black source stays.  Xor: a black source inverts.
     Bic: a black source erases to white. *)
  (xfer Or s d = bits 0 s d 24) ∧
  (xfer Xor s d = bits 2 (nsub 16777215 s) d 24) ∧
  (xfer Bic s d = bits 1 (nsub 16777215 s) d 24) ∧
  (xfer (Blend a) s d =
    mix a (chan s 2) (chan d 2) * 65536 + mix a (chan s 1) (chan d 1) * 256 +
    mix a (chan s 0) (chan d 0))
End

(* ---------- paints ---------- *)

Definition paint_at_def:
  (paint_at (Solid c) (x:int) (y:int) = c) ∧
  (paint_at (Pat rows fg bg ax ay) x y =
    (if bit_at rows (imod (isub x ax) 8) (imod (isub y ay) 8) then fg else bg)) ∧
  (paint_at (Img ax ay rows) x y =
    (case inth rows (isub y ay) of
       NONE => 0
     | SOME r => (case inth r (isub x ax) of NONE => 0 | SOME c => c)))
End

Definition paint_shift_def:
  (paint_shift (dx:int) (dy:int) (Solid c) = Solid c) ∧
  (paint_shift dx dy (Pat rows fg bg ax ay) = Pat rows fg bg (ax + dx) (ay + dy)) ∧
  (paint_shift dx dy (Img ax ay rows) = Img (ax + dx) (ay + dy) rows)
End

Theorem sub_arith:
  (x:int) - (a + d) = x - d - a
Proof
  intLib.ARITH_TAC
QED

Theorem paint_shift_at:
  ∀p dx dy x y. paint_at (paint_shift dx dy p) x y = paint_at p (x - dx) (y - dy)
Proof
  Cases >> simp[paint_shift_def, paint_at_def, sub_arith]
QED

(* ---------- pictures ---------- *)

Definition op_at_def:
  op_at (rg, pt, m) (x:int) (y:int) (c:num) =
    if rgn_has rg x y then xfer m (paint_at pt x y) c else c
End

Definition pic_at_def:
  (pic_at [] (x:int) (y:int) (c:num) = c) ∧
  (pic_at (op::pic) x y c = pic_at pic x y (op_at op x y c))
End

Definition pic_shift_def:
  (pic_shift (dx:int) (dy:int) [] = []) ∧
  (pic_shift dx dy ((rg, pt, m)::pic) =
    (Shift dx dy rg, paint_shift dx dy pt, m) :: pic_shift dx dy pic)
End

Theorem pic_shift_at:
  ∀pic dx dy x y c.
    pic_at (pic_shift dx dy pic) x y c = pic_at pic (x - dx) (y - dy) c
Proof
  Induct >> simp[pic_shift_def, pic_at_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[pic_shift_def, pic_at_def, op_at_def, rgn_has_def, paint_shift_at]
QED

(* ---------- the device contract ---------- *)

(* a span: scan line, [x0, x1), paint, mode.  A framebuffer is a function
   from pixel to colour; the device's own clipping to 1024 by 768 is the
   restriction of that function and needs no clause here, because the
   compositor emits no span outside the screen (qdSurf.cstep_frame). *)
Definition span_app_def:
  span_app ((y:int), (x0:int), (x1:int), pt, m) fb =
    λ px py. if py = y ∧ x0 ≤ px ∧ px < x1
            then xfer m (paint_at pt px py) (fb px py) else fb px py
End

Definition spans_app_def:
  (spans_app [] fb = fb) ∧
  (spans_app (s::ss) fb = spans_app ss (span_app s fb))
End

Theorem spans_app_append:
  ∀a b fb. spans_app (a ++ b) fb = spans_app b (spans_app a fb)
Proof
  Induct >> simp[spans_app_def]
QED

(* ---------- emitting ---------- *)

Definition row_spans_def:
  (row_spans (y:int) pt m [] = []) ∧
  (row_spans y pt m (((a:int), (b:int))::r) = (y, a, b, pt, m) :: row_spans y pt m r)
End

(* the spans of one operation on scan line y, inside the damage row dm *)
Definition op_spans_def:
  op_spans dm (y:int) (rg, pt, m) = row_spans y pt m (row_inter (rgn_row rg y) dm)
End

Definition pic_spans_def:
  (pic_spans dm (y:int) [] = []) ∧
  (pic_spans dm y (op::pic) = op_spans dm y op ++ pic_spans dm y pic)
End

Theorem row_spans_app:
  ∀r fb. row_disj r ⇒
    spans_app (row_spans y pt m r) fb x y' =
      if y' = y ∧ row_has r x then xfer m (paint_at pt x y) (fb x y) else fb x y'
Proof
  Induct >> simp[row_spans_def, spans_app_def, row_has_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[row_spans_def, spans_app_def, row_disj_def, row_has_def] >> strip_tac >>
  simp[span_app_def] >> gvs[in_span_def] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem op_spans_app:
  row_disj dm ⇒
  spans_app (op_spans dm y op) fb x y' =
    if y' = y ∧ row_has dm x then op_at op x y (fb x y) else fb x y'
Proof
  PairCases_on `op` >> strip_tac >>
  `row_disj (row_inter (rgn_row op0 y) dm)` by simp[row_inter_disj, rgn_row_disj] >>
  simp[op_spans_def, row_spans_app, row_inter_has, rgn_row_has, op_at_def] >>
  rw[] >> gvs[]
QED

(* One scan line of a picture, through the device, inside the damage. *)
Theorem pic_spans_app:
  ∀pic fb. row_disj dm ⇒
    spans_app (pic_spans dm y pic) fb x y' =
      if y' = y ∧ row_has dm x then pic_at pic x y (fb x y) else fb x y'
Proof
  Induct >>
  simp[pic_spans_def, pic_at_def, spans_app_def, spans_app_append, op_spans_app] >>
  rw[]
QED
