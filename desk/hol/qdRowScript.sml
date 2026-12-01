(*
  UNBUILT (written on a machine with no HOL; queued in desk/BUILD-QUEUE.md).

  Scan lines.  A row is a list of half-open spans [a,b) of one scan line.
  The algebra of regions (qdRegion) is this algebra applied line by line,
  and the framebuffer device's contract (qdSpan) is stated on spans.

  Every Definition here except `runs` is in the fragment res/derive renders
  to CakeML (first-order clauses); `runs` is the proof-side form of the
  first-order scanners of qdRegion.

  Theorems:
    row_inter_has, row_diff_has, row_union_has
        intersection, difference and union of rows are the set operations
    row_inter_disj, row_diff_disj, row_union_disj
        and keep spans pairwise disjoint, so that a transfer mode that is
        not idempotent (Xor, Blend) touches each pixel once
    runs_has, runs_disj
        scanning a predicate over [x, x+n) gives exactly its pixels
*)
Theory qdRow
Ancestors
  arithmetic list rich_list pair option integer resBase
Libs
  intLib

(* the arithmetic res/derive takes from its prelude, unfolded for proof *)
Theorem prim_simps[simp] =
  LIST_CONJ [resBaseTheory.isub_def, resBaseTheory.nsub_def, resBaseTheory.idiv_def,
             resBaseTheory.imod_def, resBaseTheory.n2i_def]

Definition imax_def:
  imax (a:int) b = if a < b then b else a
End

Definition imin_def:
  imin (a:int) b = if a < b then a else b
End

Definition in_span_def:
  in_span ((a:int), (b:int)) x ⇔ a ≤ x ∧ x < b
End

Definition row_has_def:
  (row_has [] (x:int) = F) ∧
  (row_has (s::r) x = (in_span s x ∨ row_has r x))
End

(* spans pairwise disjoint.  Specification only (it quantifies over pixels),
   so it is written with Define and res/derive, which reads Definition blocks,
   leaves it out of the program. *)
val row_disj_def = Define ‘
  (row_disj [] = T) ∧
  (row_disj (s::r) = ((∀x. in_span s x ⇒ ¬row_has r x) ∧ row_disj r))’;

Theorem row_has_append[simp]:
  ∀a b x. row_has (a ++ b) x ⇔ row_has a x ∨ row_has b x
Proof
  Induct >> simp[row_has_def] >> metis_tac[]
QED

Theorem row_disj_append:
  ∀a b. row_disj (a ++ b) ⇔
        row_disj a ∧ row_disj b ∧ ∀x. row_has a x ⇒ ¬row_has b x
Proof
  Induct >> simp[row_disj_def, row_has_def] >> metis_tac[]
QED

(* ---------- two spans ---------- *)

Definition span_clip_def:
  span_clip ((a:int), (b:int)) ((c:int), (d:int)) =
    if imax a c < imin b d then [(imax a c, imin b d)] else []
End

Definition span_cut_def:
  span_cut ((a:int), (b:int)) ((c:int), (d:int)) =
    (if a < imin b c then [(a, imin b c)] else []) ++
    (if imax a d < b then [(imax a d, b)] else [])
End

(* the arithmetic, stated with no hypotheses so that one decision procedure
   call settles each *)
Theorem clip_arith[local]:
  (imax a c ≤ x ∧ x < imin b d ⇔ (a ≤ x ∧ x < b) ∧ c ≤ x ∧ x < d) ∧
  (¬(imax a c < imin b d) ⇒ ¬((a ≤ x ∧ x < b) ∧ c ≤ x ∧ x < d))
Proof
  simp[imax_def, imin_def] >> intLib.ARITH_TAC
QED

Theorem cut_arith[local]:
  ((a ≤ x ∧ x < imin b c) ∨ (imax a d ≤ x ∧ x < b) ⇔
   (a ≤ x ∧ x < b) ∧ ¬(c ≤ x ∧ x < d)) ∧
  (¬(a < imin b c) ⇒ ¬(a ≤ x ∧ x < imin b c)) ∧
  (¬(imax a d < b) ⇒ ¬(imax a d ≤ x ∧ x < b)) ∧
  ¬((a ≤ x ∧ x < imin b c) ∧ imax a d ≤ x ∧ x < b ∧ c ≤ d) ∧
  (a ≤ x ∧ x < imin b c ⇒ ¬(imax a d ≤ y ∧ y < b ∧ y = x ∧ c ≤ d))
Proof
  simp[imax_def, imin_def] >> intLib.ARITH_TAC
QED

Theorem span_clip_has:
  row_has (span_clip s t) x ⇔ in_span s x ∧ in_span t x
Proof
  PairCases_on `s` >> PairCases_on `t` >>
  rw[span_clip_def, row_has_def, in_span_def] >> metis_tac[clip_arith]
QED

Theorem span_cut_has:
  row_has (span_cut s t) x ⇔ in_span s x ∧ ¬in_span t x
Proof
  PairCases_on `s` >> PairCases_on `t` >>
  rw[span_cut_def, row_has_def, in_span_def] >> metis_tac[cut_arith]
QED

Theorem span_clip_disj:
  row_disj (span_clip s t)
Proof
  PairCases_on `s` >> PairCases_on `t` >>
  rw[span_clip_def, row_disj_def, row_has_def]
QED

(* the two pieces of a cut lie on opposite sides of the cutting span when it
   is not empty, and when it is empty the first piece is the whole span and
   the second is empty or equal to it; stated through the pixels *)
Theorem span_cut_disj:
  row_disj (span_cut s t)
Proof
  PairCases_on `s` >> PairCases_on `t` >>
  rw[span_cut_def, row_disj_def, row_has_def, in_span_def,
     imax_def, imin_def] >>
  rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

(* ---------- rows ---------- *)

Definition clip_row_def:
  (clip_row s [] = []) ∧
  (clip_row s (t::r) = span_clip s t ++ clip_row s r)
End

Definition row_inter_def:
  (row_inter [] r = []) ∧
  (row_inter (s::ss) r = clip_row s r ++ row_inter ss r)
End

Definition row_cut_def:
  (row_cut [] t = []) ∧
  (row_cut (s::ss) t = span_cut s t ++ row_cut ss t)
End

Definition row_diff_def:
  (row_diff a [] = a) ∧
  (row_diff a (t::ts) = row_diff (row_cut a t) ts)
End

Definition row_union_def:
  row_union a b = a ++ row_diff b a
End

Theorem clip_row_has:
  ∀r s x. row_has (clip_row s r) x ⇔ in_span s x ∧ row_has r x
Proof
  Induct >> simp[clip_row_def, row_has_def, span_clip_has] >> metis_tac[]
QED

Theorem row_inter_has:
  ∀a b x. row_has (row_inter a b) x ⇔ row_has a x ∧ row_has b x
Proof
  Induct >> simp[row_inter_def, row_has_def, clip_row_has] >> metis_tac[]
QED

Theorem row_cut_has:
  ∀a t x. row_has (row_cut a t) x ⇔ row_has a x ∧ ¬in_span t x
Proof
  Induct >> simp[row_cut_def, row_has_def, span_cut_has] >> metis_tac[]
QED

Theorem row_diff_has:
  ∀b a x. row_has (row_diff a b) x ⇔ row_has a x ∧ ¬row_has b x
Proof
  Induct >> simp[row_diff_def, row_has_def, row_cut_has] >> metis_tac[]
QED

Theorem row_union_has:
  row_has (row_union a b) x ⇔ row_has a x ∨ row_has b x
Proof
  simp[row_union_def, row_diff_has] >> metis_tac[]
QED

Theorem clip_row_disj:
  ∀r s. row_disj r ⇒ row_disj (clip_row s r)
Proof
  Induct >> simp[clip_row_def, row_disj_def] >> rw[] >>
  simp[row_disj_append, span_clip_disj, span_clip_has, clip_row_has] >>
  metis_tac[]
QED

Theorem row_inter_disj:
  ∀a b. row_disj a ∧ row_disj b ⇒ row_disj (row_inter a b)
Proof
  Induct >> simp[row_inter_def, row_disj_def] >> rw[] >>
  simp[row_disj_append, clip_row_disj, clip_row_has, row_inter_has] >>
  metis_tac[]
QED

Theorem row_cut_disj:
  ∀a t. row_disj a ⇒ row_disj (row_cut a t)
Proof
  Induct >> simp[row_cut_def, row_disj_def] >> rw[] >>
  simp[row_disj_append, span_cut_disj, span_cut_has, row_cut_has] >>
  metis_tac[]
QED

Theorem row_diff_disj:
  ∀b a. row_disj a ⇒ row_disj (row_diff a b)
Proof
  Induct >> simp[row_diff_def] >> metis_tac[row_cut_disj]
QED

Theorem row_union_disj:
  row_disj a ∧ row_disj b ⇒ row_disj (row_union a b)
Proof
  simp[row_union_def, row_disj_append, row_diff_disj, row_diff_has]
QED

(* ---------- scan conversion of a predicate ---------- *)

(* put pixel x in front of a row whose pixels are all to the right of x *)
Definition cons_run_def:
  (cons_run (x:int) [] = [(x, x + 1)]) ∧
  (cons_run x ((a,b)::r) =
    if a = x + 1 then (x, imax b (x + 1)) :: r else (x, x + 1) :: (a,b) :: r)
End

(* the pixels of [x, x + n) that satisfy pr, as maximal runs *)
Definition runs_def:
  (runs pr (x:int) 0 = []) ∧
  (runs pr x (SUC n) =
    if pr x then cons_run x (runs pr (x + 1) n) else runs pr (x + 1) n)
End

Theorem run_arith[local]:
  (x ≤ z ∧ z < x + 1 ⇔ z = x) ∧
  (x ≤ z ∧ z < imax b (x + 1) ⇔ z = x ∨ (x + 1 ≤ z ∧ z < b)) ∧
  ¬(x ≤ z ∧ z < x + 0) ∧
  (x ≤ z ∧ z < x + (&n + 1) ⇔ z = x ∨ (x + 1 ≤ z ∧ z < x + 1 + &n)) ∧
  (x + 1 ≤ z ⇒ x < z) ∧ (x < z ⇒ z ≠ x)
Proof
  simp[imax_def] >> intLib.ARITH_TAC
QED

Theorem cons_run_has:
  ∀r x z. row_has (cons_run x r) z ⇔ z = x ∨ row_has r z
Proof
  Cases >> simp[cons_run_def, row_has_def, in_span_def, run_arith] >>
  PairCases_on `h` >>
  rw[cons_run_def, row_has_def, in_span_def, run_arith] >> metis_tac[]
QED

Theorem runs_has:
  ∀n pr x z. row_has (runs pr x n) z ⇔ x ≤ z ∧ z < x + &n ∧ pr z
Proof
  Induct >> rw[runs_def, row_has_def, cons_run_has, integerTheory.INT] >>
  metis_tac[run_arith]
QED

Theorem cons_run_disj:
  ∀r x. row_disj r ∧ (∀z. row_has r z ⇒ x < z) ⇒ row_disj (cons_run x r)
Proof
  Cases >> simp[cons_run_def, row_disj_def, row_has_def] >>
  PairCases_on `h` >>
  rw[cons_run_def, row_disj_def, row_has_def, in_span_def, run_arith] >>
  gvs[in_span_def] >> metis_tac[run_arith]
QED

Theorem runs_disj:
  ∀n pr x. row_disj (runs pr x n)
Proof
  Induct >> simp[runs_def, row_disj_def] >> rw[] >>
  irule cons_run_disj >> simp[runs_has] >> metis_tac[run_arith]
QED

(* ---------- a row moved sideways, and doubled ---------- *)

Definition row_shift_def:
  (row_shift (d:int) [] = []) ∧
  (row_shift d ((a,b)::r) = (a + d, b + d) :: row_shift d r)
End

Definition row_dbl_def:
  (row_dbl [] = []) ∧
  (row_dbl (((a:int), (b:int))::r) = (2 * a, 2 * b) :: row_dbl r)
End

Theorem shift_arith[local]:
  (a + d ≤ x ∧ x < b + d ⇔ a ≤ x - d ∧ x - d < b) ∧
  (2 * a ≤ x ∧ x < 2 * b ⇔ a ≤ x / 2 ∧ x / 2 < b)
Proof
  intLib.ARITH_TAC
QED

Theorem row_shift_has:
  ∀r d x. row_has (row_shift d r) x ⇔ row_has r (x - d)
Proof
  Induct >> simp[row_shift_def, row_has_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[row_shift_def, row_has_def, in_span_def, shift_arith]
QED

Theorem row_dbl_has:
  ∀r x. row_has (row_dbl r) x ⇔ row_has r (x / 2)
Proof
  Induct >> simp[row_dbl_def, row_has_def] >> rpt gen_tac >>
  PairCases_on `h` >> simp[row_dbl_def, row_has_def, in_span_def, shift_arith]
QED

Theorem row_shift_disj:
  ∀r d. row_disj r ⇒ row_disj (row_shift d r)
Proof
  Induct >> simp[row_shift_def, row_disj_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[row_shift_def, row_disj_def, row_shift_has, in_span_def, shift_arith] >>
  metis_tac[]
QED

Theorem row_dbl_disj:
  ∀r. row_disj r ⇒ row_disj (row_dbl r)
Proof
  Induct >> simp[row_dbl_def, row_disj_def] >> rpt gen_tac >>
  PairCases_on `h` >>
  simp[row_dbl_def, row_disj_def, row_dbl_has, in_span_def, shift_arith] >>
  metis_tac[]
QED
