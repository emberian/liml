Theory presentedClockMergeModel
Ancestors presentedClockMergePrior fiberQuantifierSummary fiberQuantifierConstraints fiberQuantifierEvidence alist list option

(* The receiving ledger fixes the variable order. A countermodel transmits
   exactly one bit per distinct mentioned key, even when many receipts cite
   it. Mounted truth off this finite support can be restored locally. *)
Definition pcuc_keys_def:
  pcuc_keys claims = nub (fql_keys claims)
End
Definition pcuc_pack_def:
  pcuc_pack claims v = MAP v (pcuc_keys claims)
End
Definition pcuc_read_def:
  pcuc_read claims p bits x =
    case ALOOKUP (ZIP (pcuc_keys claims,bits)) x of
      NONE => fqev_fill F p x | SOME b => b
End
Definition pcuc_check_def:
  pcuc_check claims p bits <=>
    LENGTH bits = LENGTH (pcuc_keys claims) /\
    fql_sat (fql_solver claims p) (pcuc_read claims p bits)
End
Definition pcuc_restore_def:
  pcuc_restore cs p bits = fql_finish cs p (pcuc_read cs p bits)
End
Triviality pcuc_lookup:
  !xs. ALOOKUP (ZIP (xs,MAP v xs)) x = if MEM x xs then SOME (v x) else NONE
Proof Induct >> simp[ZIP,ALOOKUP_def] >> rw[] >> gvs[]
QED
Theorem pcuc_roundtrip:
  pcuc_read cs p (pcuc_pack cs v) = fql_finish cs p v
Proof simp[FUN_EQ_THM,pcuc_read_def,pcuc_pack_def,pcuc_lookup,pcuc_keys_def,MEM_nub,fql_finish_def] >> rw[]
QED
Theorem pcuc_model_valid:
  pcuc_check claims p bits ==> fqg_ok claims p (pcuc_restore claims p bits)
Proof simp[pcuc_check_def,pcuc_restore_def] >> metis_tac[fql_restore]
QED
Theorem pcuc_pack_valid:
  fqg_ok claims p v ==> pcuc_check claims p (pcuc_pack claims v)
Proof
  strip_tac >> pure_rewrite_tac[pcuc_check_def,pcuc_roundtrip] >>
  simp[pcuc_pack_def] >> metis_tac[fql_forget,fql_restore]
QED
Definition pcuc_opposite_def:
  pcuc_opposite claims l r b =
    FQGClaim T [r] (~b)::FQGClaim T [l] b::claims
End
Theorem pcuc_conflict_iff:
  (?bits. pcuc_check (pcuc_opposite cs l r b) p bits) <=>
  ?v. fqg_ok cs p v /\ v l = b /\ v r = ~b
Proof
  `(?bits. pcuc_check (pcuc_opposite cs l r b) p bits) <=>
    ?u. fqg_ok (pcuc_opposite cs l r b) p u` by metis_tac[pcuc_pack_valid,pcuc_model_valid] >>
  simp[pcuc_opposite_def,fqg_ok_def,fqg_true_def,fqev_eval_def] >> metis_tac[]
QED
Theorem pcuc_local_recheck:
  pcuc_check (pcuc_opposite cs l r b) p bits ==>
    let v = pcuc_restore (pcuc_opposite cs l r b) p bits in fqg_ok cs p v /\ v l = b /\ v r = ~b
Proof strip_tac >> drule pcuc_model_valid >> simp[LET_THM,pcuc_opposite_def,fqg_ok_def,fqg_true_def,fqev_eval_def] >> metis_tac[]
QED
Theorem pcuc_audit_payload:
  pcu_audit cs p rows target src = PCUConflict a x v ==>
    MEM a rows /\ MEM x rows /\ target a = target x /\
    pcuc_check (pcuc_opposite cs (src a) (src x) (v (src a))) p
      (pcuc_pack (pcuc_opposite cs (src a) (src x) (v (src a))) v)
Proof
  strip_tac >> drule (CONJUNCT2 (CONJUNCT2 pcu_cases)) >> strip_tac >> simp[] >>
  irule pcuc_pack_valid >> simp[pcuc_opposite_def,fqg_ok_def,fqg_true_def,fqev_eval_def] >>
  gvs[fqg_ok_def] >> metis_tac[BOOL_CASES_AX]
QED
