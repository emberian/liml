Theory scopedInteractionResidual
Ancestors scopedDebtAdmission scopedReplyFamily scopedFamilyGrowth list pair pred_set

(* A reusable projection of an already reached family. An owner withdraws
   and then supplies facts at its cut. Only the required triples may
   appear in the public delta, in their original first-use order. *)
Definition sir_cut_def:
  sir_cut fs withdrawn supplied = supplied ++ FILTER (λg. ~MEM g withdrawn) fs
End

Definition sir_update_def:
  sir_update required oldDebt withdrawn supplied =
    FILTER (λg. (MEM g oldDebt \/ MEM g withdrawn) /\ ~MEM g supplied) required
End

Triviality sir_filter_ext:
  !xs. (!x. MEM x xs ==> (p x <=> q x)) ==> FILTER p xs = FILTER q xs
Proof Induct >> simp[] >> metis_tac[]
QED

Theorem sir_project:
  sf_holes fs slots = FILTER (λg. ~MEM g fs) (sf_holes [] slots)
Proof
  mp_tac (Q.INST [`offers` |-> `fs`, `fs` |-> `[]`, `slots` |-> `slots`] sfg_after_funding) >>
  simp[]
QED

Theorem sir_update_exact:
  sir_update (sf_holes [] slots) (sf_holes fs slots) withdrawn supplied =
    sf_holes (sir_cut fs withdrawn supplied) slots
Proof
  once_rewrite_tac [Q.INST [`fs` |-> `sir_cut fs withdrawn supplied`] sir_project] >>
  simp[sir_update_def] >> irule sir_filter_ext >>
  simp[sf_holes_mem,sir_cut_def,MEM_FILTER] >> metis_tac[]
QED

(* Order matters. A second withdrawal can undo a first grant. A second
   grant overrides both rounds of withdrawal. This also holds for batches
   naming the same ground through several different active sites. *)
Theorem sir_updates_compose:
  let required = sf_holes [] slots in
    sir_update required (sir_update required (sf_holes fs slots) w1 s1) w2 s2 =
    sir_update required (sf_holes fs slots) (w1 ++ w2)
               (s2 ++ FILTER (λg. ~MEM g w2) s1)
Proof
  simp[LET_THM,sir_update_exact] >> irule sdp_bank_ext >>
  simp[sir_cut_def,EXTENSION,MEM_FILTER] >> metis_tac[]
QED

(* The missing projection is a complete observable of the current cut
   restricted to this reached family, even when many sites name one fact. *)
Theorem sir_same_projection:
  sf_holes fs slots = sf_holes gs slots <=>
    !g. MEM g (MAP SND slots) ==> (MEM g fs <=> MEM g gs)
Proof
  eq_tac >- metis_tac[sf_holes_mem] >> strip_tac >>
  once_rewrite_tac[sir_project] >> irule sir_filter_ext >> simp[sf_holes_mem]
QED

Theorem sir_wait_reaction:
  sf_gate fs ed q row j = SFWait slots oldDebt ==>
    let residual = sir_update (sf_holes [] slots) oldDebt withdrawn supplied in
      sf_gate (sir_cut fs withdrawn supplied) ed q row j =
        if residual = [] then SFPaid slots else SFWait slots residual
Proof
  strip_tac >> imp_res_tac sdp_reached >>
  simp[sir_update_exact,LET_THM,sdp_view_def]
QED
