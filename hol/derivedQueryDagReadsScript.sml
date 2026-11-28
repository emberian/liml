Theory derivedQueryDagReads
Ancestors
  derivedQueryDag derivedQueryHeightStage derivedQueryCitation list pred_set option pair

(* The host resolves an immutable table that has passed the local collision
   check. FIND implements the same partial map, with any table ordering. *)
Definition qdr_lookup_def:
  qdr_lookup tag rows p = FIND (λb. tag b = p) rows
End

Theorem qdr_lookup_unknown:
  qdr_lookup tag rows p = NONE <=> p NOTIN IMAGE tag (set rows)
Proof Induct_on `rows` >> gvs[qdr_lookup_def,FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality qdr_found:
  !r. qdr_lookup tag rows p = SOME r ==> MEM r rows /\ tag r = p
Proof
  Induct_on `rows` >> gvs[qdr_lookup_def,FIND_thm] >> rw[] >> gvs[]
QED

Theorem qdr_lookup_local:
  qc_unique tag (set rows) /\ MEM b rows ==> qdr_lookup tag rows (tag b) = SOME b
Proof
  strip_tac >> Cases_on `qdr_lookup tag rows (tag b)`
  >- (gvs[qdr_lookup_unknown,IN_IMAGE] >> metis_tac[]) >>
  imp_res_tac qdr_found >> fs[qc_unique_def] >> metis_tac[]
QED

Datatype:
  qdr_op = QDRConclusion | QDROrigin num | QDRPremise num
End

Datatype:
  qdr_reply = QDRNat num | QDRSlot bool num
End

Definition qdr_pack_def:
  qdr_pack NONE = QDRSlot F 0 /\ qdr_pack (SOME x) = QDRSlot T x
End

Definition qdr_column_def:
  qdr_column c origin kids QDRConclusion = QDRNat c /\
  qdr_column c origin kids (QDROrigin k) = qdr_pack (oEL k origin) /\
  qdr_column c origin kids (QDRPremise k) = qdr_pack (oEL k kids)
End

(* Every established answer, even the empty-slot sentinel, carries the
   family and actual proof that vouched for the answer at the receiver. *)
Definition qdr_read_def:
  qdr_read tag rows family p op =
    case qdr_lookup tag rows p of
      SOME (QCProof c origin kids) => SOME (qdr_column c origin kids op,[family;p])
    | _ => NONE
End

Theorem qdr_withheld:
  qc_unique tag (set rows) ==>
  (qdr_read tag rows family p op = NONE <=>
   p NOTIN IMAGE tag (set rows) \/ ?s. MEM (QCStatement s) rows /\ tag (QCStatement s) = p)
Proof
  strip_tac >> Cases_on `qdr_lookup tag rows p`
  >- simp[qdr_read_def,GSYM qdr_lookup_unknown] >>
  Cases_on `x` >> simp[qdr_read_def,GSYM qdr_lookup_unknown] >>
  metis_tac[qdr_found,qdr_lookup_local,SOME_11,DB.fetch "derivedQueryCitation" "qc_body_distinct"]
QED

Triviality qdr_refs:
  LIST_REL (qc_realizes tag pool n) kids ids ==> qhs_refs tag kids = ids
Proof
  qid_spec_tac `ids` >> Induct_on `kids` >> Cases_on `ids` >> simp[qhs_ref_def] >>
  metis_tac[qhs_held_reference]
QED

Theorem qdr_tree_read:
  qc_unique tag (set rows) /\ qc_realizes tag (set rows) n (QCNode s origin kids) p ==>
  qdr_read tag rows family p op =
    SOME (qdr_column (tag (QCStatement s)) origin (qhs_refs tag kids) op,[family;p])
Proof
  Cases_on `n` >> simp[qc_realizes_def] >> rpt strip_tac >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV ETA_CONV)) >>
  `qhs_refs tag kids = ids` by metis_tac[qdr_refs] >>
  gvs[qc_held_def,qc_proof_id_def,qc_proof_body_def] >>
  simp[qdr_read_def,qdr_lookup_local]
QED

Triviality qdr_provenance:
  qdr_read tag xs family p op = SOME (v,ev) ==> ev = [family;p]
Proof
  Cases_on `qdr_lookup tag xs p` >> simp[qdr_read_def] >> Cases_on `x` >> simp[]
QED

Theorem qdr_receipt_identity:
  qdr_read tag xs F1 p op = SOME (v,ev) /\
  qdr_read tag' ys F2 q op' = SOME (w,ew) ==>
  ((v,ev) = (w,ew) <=> v = w /\ F1 = F2 /\ p = q)
Proof
  strip_tac >> imp_res_tac qdr_provenance >> gvs[]
QED

Theorem qdr_ref_slot:
  !kids k. oEL k (qhs_refs tag kids) = OPTION_MAP (qhs_ref tag) (oEL k kids)
Proof Induct >> Cases_on `k` >> simp[qhs_ref_def,oEL_def]
QED

Theorem qdr_child_held:
  qc_realizes tag pool (SUC n) (QCNode s origin kids) p /\ oEL k kids = SOME t ==>
  qc_realizes tag pool n t (qhs_ref tag t)
Proof
  rw[qc_realizes_def] >> fs[oEL_EQ_EL,LIST_REL_EL_EQN] >>
  qpat_x_assum `!i. _` drule >> metis_tac[qhs_held_reference]
QED

Definition qdr_seek_def:
  qdr_seek read [] p = SOME p /\
  qdr_seek read (k::path) p =
    case read p (QDRPremise k) of
      SOME (QDRSlot T child,ev) => qdr_seek read path child
    | _ => NONE
End

(* This is the actual operation that advances a resident by one edge. *)
Theorem qdr_seek_cons:
  qc_unique tag (set rows) /\ qc_realizes tag (set rows) n (QCNode s origin kids) p ==>
  qdr_seek (qdr_read tag rows family) (k::path) p =
    case oEL k kids of NONE => NONE
    | SOME child => qdr_seek (qdr_read tag rows family) path (qhs_ref tag child)
Proof
  strip_tac >>
  `qdr_read tag rows family p (QDRPremise k) =
    SOME (qdr_column (tag (QCStatement s)) origin (qhs_refs tag kids) (QDRPremise k),[family;p])`
    by metis_tac[qdr_tree_read] >>
  simp[qdr_seek_def,qdr_column_def,qdr_ref_slot] >>
  Cases_on `oEL k kids` >> simp[qdr_pack_def]
QED
