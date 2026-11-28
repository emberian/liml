Theory derivedQueryHeightStage
Ancestors
  derivedQueryHeight derivedQueryCitation derivedQueryFixedPoint frontierObservation
  frontierContinuity frontierPasting frontierReplay derivedQueryLexical scopedOperationProgram list option pair arithmetic

(* Each resident can project its premises differently. The oracle stores the
   full rank-erased tree even if a particular body reads only its value. *)
Definition qhs_key_def:
  qhs_key (QCNode (k,v) origin kids) = k
End

Definition qhs_tape_def:
  qhs_tape obs kids = MAP (λt. (qhs_key t,obs t)) kids
End

Definition qhs_body_def:
  qhs_body step entry obs (k,v) kids <=>
    fo_certificate (step k) (entry k) (qhs_tape (obs k) kids) v
End

Definition qhs_supported_def:
  qhs_supported db kids <=> EVERY (λt. db (qhs_key t) = SOME t) kids
End

Triviality qhs_supports:
  qhs_supported db kids ==>
    fp_supports (λk. OPTION_MAP obs (db k)) (qhs_tape obs kids)
Proof simp[qhs_supported_def,fp_supports_def,qhs_tape_def,MEM_MAP,EVERY_MEM] >> metis_tac[OPTION_MAP_DEF]
QED

Triviality qhs_kids_unique:
  !left right. qhs_supported db left /\ qhs_supported db right /\
    qhs_tape obs left = qhs_tape obs right ==> left = right
Proof
  Induct_on `left` >> Cases_on `right` >> fs[qhs_supported_def,qhs_tape_def] >> metis_tac[SOME_11]
QED

Definition qhs_emits_def:
  qhs_emits step entry obs db k t <=>
    ?v kids. t = QCNode (k,v) [] kids /\
       qhs_body step entry obs (k,v) kids /\ qhs_supported db kids
End

Theorem qhs_determinate:
  qhs_emits step entry obs db k a /\ qhs_emits step entry obs db k b ==> a = b
Proof
  rw[qhs_emits_def,qhs_body_def] >>
  `fo_terminal (step k) (λj. OPTION_MAP (obs k) (db j)) (entry k) (qhs_tape (obs k) kids) v /\
   fo_terminal (step k) (λj. OPTION_MAP (obs k) (db j)) (entry k) (qhs_tape (obs k) kids') v'` by
      (simp[fo_terminal_def] >> metis_tac[qhs_supports]) >>
  metis_tac[fo_unique,qhs_kids_unique]
QED

Definition qhs_choose_def:
  qhs_choose step entry obs db k =
    if ?t. qhs_emits step entry obs db k t then
      SOME (@t. qhs_emits step entry obs db k t) else NONE
End

Theorem qhs_choose_some:
  qhs_choose step entry obs db k = SOME t <=> qhs_emits step entry obs db k t
Proof rw[qhs_choose_def] >> metis_tac[SELECT_AX,qhs_determinate]
QED

Definition qhs_cut_def:
  qhs_cut prim leaf lower k =
    if prim k then OPTION_MAP (λ(v,o'). QCNode (k,v) o' []) (leaf k)
    else lower k
End

Definition qhs_layer_def:
  qhs_layer prim leaf step entry obs lower =
    qhs_choose step entry obs (qhs_cut prim leaf lower)
End

Definition qhs_eval_def:
  qhs_eval prim leaf step entry obs n =
    qhs_cut prim leaf (dq_stage (qhs_layer prim leaf step entry obs) n)
End

Definition qhs_pin_def:
  qhs_pin leaf (k,v) origin <=> leaf k = SOME (v,origin)
End

Triviality qhs_leaf:
  OPTION_MAP (λ(v,o'). QCNode (k,v) o' []) (leaf k) =
     SOME (QCNode (j,a) origin kids) <=>
  k = j /\ kids = [] /\ leaf k = SOME (a,origin)
Proof
  Cases_on `leaf k` >> simp[] >> Cases_on `x` >> simp[] >> metis_tac[]
QED

Triviality qhs_zero:
  qhs_eval prim leaf step entry obs 0 k =
  if prim k then OPTION_MAP (λ(v,o'). QCNode (k,v) o' []) (leaf k) else NONE
Proof simp[qhs_eval_def,qhs_cut_def,dq_stage_def]
QED

Triviality qhs_suc:
  qhs_eval prim leaf step entry obs (SUC n) k =
  if prim k then OPTION_MAP (λ(v,o'). QCNode (k,v) o' []) (leaf k)
  else qhs_choose step entry obs (qhs_eval prim leaf step entry obs n) k
Proof simp[qhs_eval_def,qhs_cut_def,dq_stage_def,qhs_layer_def]
QED

Theorem qhs_rank:
  !n k t. qhs_eval prim leaf step entry obs n k = SOME t <=>
    k = qhs_key t /\ qh_at (λs. prim (FST s)) (qhs_pin leaf) (qhs_body step entry obs) n t
Proof
  Induct >> rpt gen_tac >> Cases_on `t` >> Cases_on `a` >>
  Cases_on `k = q` >> Cases_on `prim k` >> Cases_on `prim q` >>
  gvs[qhs_zero,qhs_suc,qh_at_def,qhs_pin_def,qhs_key_def,qhs_leaf,
      qhs_choose_some,qhs_emits_def,qhs_supported_def,EVERY_MEM,EXISTS_PROD]
QED

Theorem qhs_exact_stage:
  qhs_eval prim leaf step entry obs n k = SOME t <=>
   k = qhs_key t /\ qh_good (λs. prim (FST s)) (qhs_pin leaf) (qhs_body step entry obs) t /\
   qh_height (λs. prim (FST s)) t <= n
Proof simp[qhs_rank,qh_exact]
QED

Theorem qhs_stable:
  qhs_eval prim leaf step entry obs m k = SOME t /\ m <= n ==>
  qhs_eval prim leaf step entry obs n k = SOME t
Proof simp[qhs_exact_stage] >> decide_tac
QED

Theorem qhs_same_cut:
  qhs_eval prim leaf step entry obs m k = SOME t /\
  qhs_eval prim leaf step entry obs n k = SOME u ==> t = u
Proof
  strip_tac >> Cases_on `m <= n` >- metis_tac[qhs_stable,SOME_11] >>
  `n <= m` by decide_tac >> metis_tac[qhs_stable,SOME_11]
QED

(* No shallower stage can produce even a different certificate with the same
   return value at this key. The deterministic cut selects one finite tree. *)
Theorem qhs_threshold:
  qhs_eval prim leaf step entry obs m k = SOME t ==>
  qhs_eval prim leaf step entry obs n k =
    if qh_height (λs. prim (FST s)) t <= n then SOME t else NONE
Proof
  strip_tac >> rw[] >- gvs[qhs_exact_stage] >>
  Cases_on `qhs_eval prim leaf step entry obs n k` >> simp[] >>
  `x = t` by metis_tac[qhs_same_cut] >> gvs[qhs_exact_stage]
QED

(* The rank-independent payload for a recursive source is projected using its
   logical address, not the decorated name of a particular unfolded layer. *)
Definition qhs_ref_def:
  qhs_ref tag (QCNode s origin kids) = qc_proof_id tag (s,origin,qhs_refs tag kids) /\
  qhs_refs tag [] = [] /\
  qhs_refs tag (t::ts) = qhs_ref tag t :: qhs_refs tag ts
End

Definition qhs_cite_def:
  qhs_cite value tag QCWhat (QCNode s origin kids) =
    (value s, qc_statement_id tag (s,origin,qhs_refs tag kids)) /\
  qhs_cite value tag QCWhy (QCNode s origin kids) =
    (value s, qhs_ref tag (QCNode s origin kids))
End

Triviality qhs_refs_map:
  !ts. qhs_refs tag ts = MAP (qhs_ref tag) ts
Proof Induct >> simp[qhs_ref_def]
QED

Theorem qhs_held_reference:
  !n t i. qc_realizes tag pool n t i ==> qhs_ref tag t = i
Proof
  Induct >- simp[qc_realizes_def] >>
  Cases_on `t` >> simp[qc_realizes_def,qhs_ref_def,qhs_refs_map] >> rpt strip_tac >>
  `MAP (qhs_ref tag) l = ids` by
    (irule LIST_EQ >> fs[LIST_REL_EL_EQN] >> simp[EL_MAP] >> metis_tac[]) >>
  gvs[]
QED

Theorem qhs_citation_threshold:
  qhs_eval prim leaf step entry obs m k = SOME t ==>
  OPTION_MAP (qhs_cite value tag mode) (qhs_eval prim leaf step entry obs n k) =
    if qh_height (λs. prim (FST s)) t <= n then SOME (qhs_cite value tag mode t) else NONE
Proof
  strip_tac >> drule (Q.INST [`n` |-> `n`] qhs_threshold) >>
  IF_CASES_TAC >> simp[]
QED

Theorem qhs_native_body:
  qhs_body (λk. dql_step eval)
    (λk. so_run_with eval (cells k) (records k) [] (program k)) obs
    (k,SOME (A,v)) kids ==>
  so_run_with eval (cells k) (records k)
     (dql_answers (qhs_tape (obs k) kids)) (program k) = SOValue A v
Proof
  simp[qhs_body_def,fo_certificate_def] >> rpt strip_tac >>
  drule dql_follow >> simp[] >> Cases_on `u` >> gvs[dql_step_def] >>
  BasicProvers.every_case_tac >> gvs[]
QED

(* A source-level citation requests its one declared target exactly once,
   then returns the selected (value, reference) as ordinary resident data. *)
Definition qhs_alias_def:
  qhs_alias target NONE = INR (target,SOME) /\
  qhs_alias target (SOME reply) = INL reply
End

Theorem qhs_alias_body:
  qhs_body (λk. qhs_alias (target k)) (λk. NONE) obs (k,v) kids <=>
    ?t. kids = [t] /\ qhs_key t = target k /\ obs k t = v
Proof
  Cases_on `kids` >> simp[qhs_body_def,qhs_tape_def,fo_certificate_def,
      af_control_def,af_next_def,qhs_alias_def] >>
  rename1 `MAP _ tail` >> Cases_on `tail` >>
  rw[qhs_body_def,qhs_tape_def,fo_certificate_def,af_control_def,af_next_def,qhs_alias_def] >>
  metis_tac[]
QED

Triviality qhs_support_mono:
  afc_le d e /\ qhs_supported (qhs_cut prim leaf d) kids ==>
  qhs_supported (qhs_cut prim leaf e) kids
Proof
  rw[qhs_supported_def,EVERY_MEM] >> fs[afc_le_def] >>
  first_x_assum drule >> rw[qhs_cut_def] >> metis_tac[]
QED

Triviality qhs_support_limit:
  afc_directed C ==>
    (qhs_supported (qhs_cut prim leaf (afc_union C)) kids <=>
     ?d. C d /\ qhs_supported (qhs_cut prim leaf d) kids)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (`afc_le (afc_union C) (afc_union C)` by simp[afc_le_def] >>
      `?d. C d /\ afc_le (afc_restrict (afc_union C) (set (MAP qhs_key kids))) d`
         by metis_tac[afc_finite_stage,FINITE_LIST_TO_SET] >>
      qexists_tac `d` >> gvs[qhs_supported_def,EVERY_MEM,afc_restrict_le_iff] >>
      rpt strip_tac >> qpat_x_assum `!u. MEM u kids ==> _` (qspec_then `t` mp_tac) >>
      Cases_on `prim (qhs_key t)` >> simp[qhs_cut_def] >> metis_tac[MEM_MAP]) >>
  metis_tac[afc_upper,qhs_support_mono]
QED

(* Scott continuity here concerns full finite derivations, including
   primitive origins. An arbitrary proof-sensitive projection used inside
   a caller can be discontinuous on raw data; this interface presents a
   complete premise as one discrete answer at its address. *)
Theorem qhs_continuous:
  dq_continuous (qhs_layer prim leaf step entry obs)
Proof
  rw[dq_continuous_def] >-
    (rw[afc_le_def,qhs_layer_def,qhs_choose_some,qhs_emits_def] >>
     metis_tac[qhs_support_mono]) >>
  simp[qhs_layer_def,qhs_choose_some,qhs_emits_def,qhs_support_limit] >>
  metis_tac[]
QED

Theorem qhs_fix_certificate:
  ~prim k ==>
  (dq_fix (qhs_layer prim leaf step entry obs) k = SOME t <=>
   k = qhs_key t /\ qh_good (λs. prim (FST s)) (qhs_pin leaf) (qhs_body step entry obs) t)
Proof
  strip_tac >>
  simp[dq_finite_unfolding,qhs_continuous] >>
  `!n. dq_stage (qhs_layer prim leaf step entry obs) n k =
       qhs_eval prim leaf step entry obs n k` by simp[qhs_eval_def,qhs_cut_def] >>
  simp[qhs_exact_stage] >> metis_tac[LESS_EQ_REFL]
QED
