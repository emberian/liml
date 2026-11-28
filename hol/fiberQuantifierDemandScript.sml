Theory fiberQuantifierDemand
Ancestors fiberQuantifier fiberQuantifierEvidence scopedObservationMethods list pair pred_set option

(* Row lookups are available from the receiving edition. Holding a property
   value for a reading pays every demand for that same reading at this cut. *)
Definition fqd_held_def:
  fqd_held (held:num set) (FQRow v i) = T /\
  fqd_held held (FQProperty x) = (x IN held)
End
Definition fqd_keys_def:
  fqd_keys events = {x | MEM (FQProperty x) events}
End
Theorem fqd_held_exact:
  EVERY (fqd_held held) events <=> fqd_keys events SUBSET held
Proof
  simp[EVERY_MEM,fqd_keys_def,SUBSET_DEF] >> eq_tac >> rpt strip_tac
  >- metis_tac[fqd_held_def] >>
  Cases_on `e` >> fs[fqd_held_def]
QED
Theorem fqd_valuation:
  fq_value a prop xs = fqev_eval a xs prop
Proof simp[fq_value_def,fq_hits_def,fqev_eval_def]
QED
Theorem fqd_both:
  fq_mount read old new added lost ==>
  ((SND (fq_exec (fqd_held held) read prop (fq_port a old new added lost)) = FQValue b <=>
    fqd_keys (fq_demands a prop old new added lost) SUBSET held /\ fqev_eval a new prop = b) /\
   (SND (fq_exec (fqd_held held) read prop (fq_direct a new)) = FQValue b <=>
    fqd_keys (fq_scans a prop SomAfter 0 new) SUBSET held /\ fqev_eval a new prop = b))
Proof
  strip_tac >> drule (Q.INST [`ok` |-> `fqd_held held`, `a` |-> `a`, `prop` |-> `prop`] fq_direct_partial) >>
  simp[fq_port_returns,fq_limit_value,fqd_held_exact,fqd_valuation]
QED
(* Exact preorder on availability domains. A counterexample bank consists
   solely of the property arguments needed by the successful computation. *)
Theorem fqd_refines:
  fq_mount read old new added lost ==>
  ((!held b.
    SND (fq_exec (fqd_held held) read prop (fq_direct a new)) = FQValue b ==>
    SND (fq_exec (fqd_held held) read prop (fq_port a old new added lost)) = FQValue b) <=>
   fqd_keys (fq_demands a prop old new added lost) SUBSET fqd_keys (fq_scans a prop SomAfter 0 new)) /\
  ((!held b.
    SND (fq_exec (fqd_held held) read prop (fq_port a old new added lost)) = FQValue b ==>
    SND (fq_exec (fqd_held held) read prop (fq_direct a new)) = FQValue b) <=>
   fqd_keys (fq_scans a prop SomAfter 0 new) SUBSET fqd_keys (fq_demands a prop old new added lost))
Proof
  strip_tac >> qpat_x_assum `fq_mount _ _ _ _ _` (fn th =>
    assume_tac (Q.GENL [`held`,`b`] (MATCH_MP fqd_both th))) >>
  simp[] >> metis_tac[SUBSET_TRANS,SUBSET_REFL]
QED

(* A paid run consults no part of prop outside its actual known cells.
   Fill those masked-off values arbitrarily; the source follows the
   same trace including its first withheld request. *)
Theorem fqd_agree:
  !tree. (!x. x IN held ==> prop x = prop' x) ==>
    fq_exec (fqd_held held) read prop tree = fq_exec (fqd_held held) read prop' tree
Proof
  Induct >> simp[fq_exec_def,fqd_held_def,LET_THM] >> rpt strip_tac >>
  rw[] >> fs[]
QED
Theorem fqd_return_certificate:
  fq_mount read old new added lost /\ fqev_extends known prop /\
  SND (fq_exec (fqd_held {x | IS_SOME (known x)}) read prop (fq_port a old new added lost)) = FQValue b ==>
  fqev_decide a new known = SOME b
Proof
  strip_tac >> rw[fqev_exact] >>
  `!x. x IN {x | IS_SOME (known x)} ==> prop x = v x` by
   (simp[IS_SOME_EXISTS] >> fs[fqev_extends_def] >> metis_tac[]) >>
  drule (Q.SPEC `fq_port a old new added lost` fqd_agree) >> strip_tac >>
  metis_tac[fqd_both]
QED

Definition fqd_read_def:
  fqd_read old new added lost s i = oEL i
    (som_rows (MAP (λv. (0n,v)) old) (MAP (λv. (0n,v)) new) added lost s)
End
(* Both residents use exactly one predicate (x <> 9); only availability
   varies. At the replacement cut 9 disappears. At the growth cut the
   known counterexample at 9 survives, even though 10 is unpaid. *)
Theorem fqd_vanished_reading:
  let read = fqd_read [9;96] [10;96] [10] [9];
      ready = fqd_held (UNIV DELETE 9);
      prop = λx:num. x <> 9 in
  fq_mount read [9;96] [10;96] [10] [9] /\
  fq_exec ready read prop (fq_port F [9;96] [10;96] [10] [9]) =
    ([FQRow SomBefore 0; FQProperty 9],FQPark (FQProperty 9)) /\
  fq_exec ready read prop (fq_direct F [10;96]) =
    ([FQRow SomAfter 0; FQProperty 10; FQRow SomAfter 1; FQProperty 96; FQRow SomAfter 2],FQValue T)
Proof
  simp[LET_THM,fq_mount_def,fq_rows_def,fqd_read_def,som_rows_def,EXTENSION] >>
  EVAL_TAC >> simp[fq_push_def]
QED
Theorem fqd_surviving_counterexample:
  let read = fqd_read [9] [10;9] [10] [];
      ready = fqd_held (UNIV DELETE 10);
      prop = λx:num. x <> 9 in
  fq_mount read [9] [10;9] [10] [] /\
  fq_exec ready read prop (fq_port F [9] [10;9] [10] []) =
    ([FQRow SomBefore 0; FQProperty 9; FQRow SomLost 0],FQValue F) /\
  fq_exec ready read prop (fq_direct F [10;9]) =
    ([FQRow SomAfter 0; FQProperty 10],FQPark (FQProperty 10))
Proof
  simp[LET_THM,fq_mount_def,fq_rows_def,fqd_read_def,som_rows_def,EXTENSION] >>
  EVAL_TAC >> simp[fq_push_def]
QED
