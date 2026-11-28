Theory presentedClockMergePriorMount
Ancestors presentedClockMergePrior presentedClockMerge presentedClockGrowth fiberQuantifierSummary list pair

(* A slot is an obligation address. A citation can depend on both the slot
   and its Boolean result. Other proofs decide whether that citation is a
   lawful payment. Hypothetical alternatives do not reuse a proof by fiat. *)
Definition pcum_slots_def:
  pcum_slots branches slots =
    FLAT (MAP (λb. MAP (λ(x,t). (b,x,t)) (slots b)) branches)
End
Definition pcum_paid_def:
  pcum_paid source give slots v b =
    MAP (λ(x,t). (x,v (source b x),give b x t (v (source b x)))) (slots b)
End
Definition pcum_key_def:
  pcum_key key land (b,x,t) = key (land b x)
End
Definition pcum_source_def:
  pcum_source source (b,x,t) = source b x
End
Theorem pcum_slot_member:
  MEM (b,x,t) (pcum_slots branches slots) <=> MEM b branches /\ MEM (x,t) (slots b)
Proof simp[pcum_slots_def,MEM_FLAT,MEM_MAP,EXISTS_PROD,PULL_EXISTS]
QED
Theorem pcum_payment_member:
  MEM (x,a,cite) (pcum_paid source give slots v b) <=>
  a = v (source b x) /\ ?t. MEM (x,t) (slots b) /\ cite = give b x t a
Proof simp[pcum_paid_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED
Theorem pcum_rows:
  pcm_consistent key (pcm_collect branches (pcum_paid source give slots v) land) <=>
  pcg_consistent (pcum_slots branches slots) (pcum_key key land) (v o pcum_source source)
Proof
  simp[pcm_consistent_exact,pcg_consistent_def,FORALL_PROD,pcm_collect_mem,
       pcum_payment_member,pcum_slot_member,pcum_key_def,pcum_source_def,pcm_point_def,pcm_value_def] >>
  metis_tac[]
QED
Theorem pcum_release:
  pcm_scoped branches (pcum_paid source give slots v) auth land points ==>
  ((?s. pcm_release key points (pcm_collect branches (pcum_paid source give slots v) land) s) <=>
    pcg_consistent (pcum_slots branches slots) (pcum_key key land) (v o pcum_source source))
Proof
  strip_tac >> simp[pcum_rows,pcm_release_def,pcm_class_release_exact,LIST_TO_SET_MAP] >>
  metis_tac[pcm_scoped_into]
QED
(* Given a separately checked payment for every slot at each admissible
   valuation, the ledger solver precisely determines whether every joint
   future valuation can be merged. The archive's own inconsistency remains
   visible in pcu_audit. *)
Theorem pcum_all_releases:
  (!v. fqg_ok claims p v ==> pcm_scoped branches (pcum_paid source give slots v) auth land points) ==>
  (pcu_safe claims p (pcum_slots branches slots) (pcum_key key land) (pcum_source source) <=>
   !v. fqg_ok claims p v ==>
     ?s. pcm_release key points (pcm_collect branches (pcum_paid source give slots v) land) s)
Proof simp[pcu_safe_def] >> metis_tac[pcum_release]
QED
