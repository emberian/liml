Theory derivedQueryDagInspector
Ancestors
  derivedQueryInspector derivedQueryDagReads derivedQueryDag derivedQueryHeightStage
  derivedQueryCitation list pred_set option pair arithmetic

Definition qdi_op_def:
  qdi_op QIConclusion = QDRConclusion /\
  qdi_op (QIOrigin k) = QDROrigin k /\ qdi_op (QIEdge k) = QDRPremise k
End

Definition qdi_decode_def:
  qdi_decode QIConclusion (QDRNat n) = SOME (QIStatement n) /\
  qdi_decode (QIOrigin k) (QDRSlot bit n) = SOME (QIWord (if bit then SOME n else NONE)) /\
  qdi_decode (QIEdge k) (QDRSlot bit n) = SOME (QIHasEdge bit) /\
  qdi_decode _ _ = NONE
End

(* Withheld reads propagate NONE. Encountering an explicit absent edge
   terminates navigation with the positive structural answer QINoNode. *)
Definition qdi_eval_def:
  qdi_eval read [] p b =
    (case read p (qdi_op b) of NONE => NONE | SOME (v,ev) => qdi_decode b v) /\
  qdi_eval read (j::path) p b =
    case read p (QDRPremise j) of
      SOME (QDRSlot T child,ev) => qdi_eval read path child b
    | SOME (QDRSlot F n,ev) => SOME QINoNode
    | _ => NONE
End

Triviality qdi_head:
  qc_unique tag (set rows) /\ qc_realizes tag (set rows) n (QCNode s os kids) p ==>
  qdi_eval (qdr_read tag rows family) [] p b = SOME (qi_tagged tag (QCNode s os kids) [] b)
Proof
  strip_tac >>
  `!op. qdr_read tag rows family p op =
    SOME (qdr_column (tag (QCStatement s)) os (qhs_refs tag kids) op,[family;p])`
     by metis_tac[qdr_tree_read] >>
  Cases_on `b` >>
  simp[qdi_eval_def,qdi_op_def,qdi_decode_def,qi_tagged_def,qi_head_def,qi_observation_map_def,
       qdr_tree_read,qdr_column_def,qdr_ref_slot] >>
  rw[oEL_THM,qdr_pack_def,qdi_decode_def]
QED

Theorem qdi_follow_held:
  !path t n ref u. qc_realizes tag pool n t ref /\ qi_follow path t = SOME u ==>
    ?m. qc_realizes tag pool m u (qhs_ref tag u)
Proof
  Induct >- (simp[qi_follow_def] >> metis_tac[qhs_held_reference]) >>
  rpt gen_tac >> Cases_on `n` >> Cases_on `t` >- simp[qc_realizes_def] >>
  simp[qi_follow_def] >> Cases_on `oEL h l` >> simp[] >> metis_tac[qdr_child_held]
QED

Theorem qdi_projection:
  !path t ref n b. qc_unique tag (set rows) /\ qc_realizes tag (set rows) n t ref ==>
  qdi_eval (qdr_read tag rows family) path ref b = SOME (qi_tagged tag t path b)
Proof
  Induct >- (Cases >> metis_tac[qdi_head]) >>
  rpt gen_tac >> Cases_on `n` >> Cases_on `t` >- simp[qc_realizes_def] >>
  strip_tac >>
  `!op. qdr_read tag rows family ref op =
    SOME (qdr_column (tag (QCStatement a)) l0 (qhs_refs tag l) op,[family;ref])`
     by metis_tac[qdr_tree_read] >>
  simp[qdi_eval_def,qdr_column_def,qdr_ref_slot] >>
  Cases_on `oEL h l` >> gvs[qdr_pack_def,qi_tagged_def,qi_observe_def,qi_follow_def,
      qi_observation_map_def] >> metis_tac[qdr_child_held]
QED

Theorem qdi_graph_projection:
  qd_load tag (set rows) [] seeds = SOME out /\ MEM (t,ref) out /\ qc_unique tag (set rows) ==>
  qdi_eval (qdr_read tag rows family) path ref b = SOME (qi_tagged tag t path b)
Proof
  strip_tac >> `qd_certified tag (set rows) 0 []` by simp[qd_certified_def] >>
  `qd_certified tag (set rows) (0 + LENGTH seeds) out` by metis_tac[qd_load_sound] >>
  fs[qd_certified_def] >> metis_tac[qdi_projection]
QED

Triviality qdi_conclusion_held:
  qc_realizes tag pool n t ref /\ qi_observe t path b = QIStatement s ==> QCStatement s IN pool
Proof
  simp[qi_observe_def] >> Cases_on `qi_follow path t` >> simp[] >> strip_tac >>
  `?m. qc_realizes tag pool m x (qhs_ref tag x)` by metis_tac[qdi_follow_held] >>
  Cases_on `m` >> Cases_on `x` >> Cases_on `b` >>
  gvs[qi_head_def,qc_realizes_def,qc_held_def,qc_statement_def]
QED

Triviality qdi_map_injective:
  qc_unique tag (old UNION new) /\
  (!s. a = QIStatement s ==> QCStatement s IN old) /\
  (!s. b = QIStatement s ==> QCStatement s IN new) ==>
  (qi_observation_map (λs. tag (QCStatement s)) a =
   qi_observation_map (λs. tag (QCStatement s)) b <=> a = b)
Proof
  Cases_on `a` >> Cases_on `b` >> simp[qi_observation_map_def,qc_unique_def] >>
  metis_tac[DB.fetch "derivedQueryCitation" "qc_body_11"]
QED

Theorem qdi_tagged_faithful:
  qc_unique tag (old UNION new) /\ qc_realizes tag old n t ref /\ qc_realizes tag new m u ref' ==>
  (qi_tagged tag t path probe = qi_tagged tag u path probe <=>
   qi_observe t path probe = qi_observe u path probe)
Proof
  strip_tac >> simp[qi_tagged_def] >> irule qdi_map_injective >>
  qexistsl_tac [`new`,`old`] >> simp[] >> metis_tac[qdi_conclusion_held]
QED

Triviality qdi_unique_parts:
  qc_unique tag (old UNION new) ==> qc_unique tag old /\ qc_unique tag new
Proof simp[qc_unique_def] >> metis_tac[]
QED

(* An observer talks separately to each site's held subgraphs. Its public
   observations factor through the unfolded derivation. Comparing the raw
   LeafAnswer origins additionally reveals the identity of each family. *)
Theorem qdi_full_abstraction:
  qc_unique tag (set xs UNION set ys) /\
  qc_realizes tag (set xs) n t ref /\ qc_realizes tag (set ys) m u ref' ==>
  (t = u <=>
   !path probe. qdi_eval (qdr_read tag xs f) path ref probe =
                qdi_eval (qdr_read tag ys g) path ref' probe)
Proof
  strip_tac >> imp_res_tac qdi_unique_parts >>
  `!p b. qdi_eval (qdr_read tag xs f) p ref b = SOME (qi_tagged tag t p b)` by metis_tac[qdi_projection] >>
  `!p b. qdi_eval (qdr_read tag ys g) p ref' b = SOME (qi_tagged tag u p b)` by metis_tac[qdi_projection] >>
  simp[] >> metis_tac[qdi_tagged_faithful,qi_equal_iff]
QED

Triviality qdi_weaken:
  !n t i. old SUBSET joined /\ qc_realizes tag old n t i ==> qc_realizes tag joined n t i
Proof
  Induct >- simp[qc_realizes_def] >> Cases_on `t` >> simp[qc_realizes_def] >> rpt strip_tac >>
  qexists_tac `ids` >> fs[qc_held_def,SUBSET_DEF] >>
  irule LIST_REL_mono >> qexists_tac `λt i. qc_realizes tag old n t i` >> simp[]
QED

Triviality qdi_registered:
  IS_SOME (qc_register tag [] (xs ++ ys)) ==> qc_unique tag (set xs UNION set ys)
Proof
  `qc_unique tag (set [])` by simp[qc_unique_def] >>
  `IS_SOME (qc_register tag [] (xs ++ ys)) <=>
    qc_unique tag (set (xs ++ ys) UNION set [])` by metis_tac[qc_register_exact] >>
  gvs[]
QED

Triviality qdi_loaded_held:
  qd_load tag (set rows) [] seeds = SOME out /\ MEM (t,i) out ==>
  qc_realizes tag (set rows) (LENGTH seeds) t i
Proof
  strip_tac >> `qd_certified tag (set rows) 0 []` by simp[qd_certified_def] >>
  `qd_certified tag (set rows) (0 + LENGTH seeds) out` by metis_tac[qd_load_sound] >>
  gvs[qd_certified_def]
QED

Theorem qdi_reads_iff:
  qc_unique tag (set xs UNION set ys) /\
  qc_realizes tag (set xs) n t i /\ qc_realizes tag (set ys) m u j ==>
  (qdi_eval (qdr_read tag xs f) p i b = qdi_eval (qdr_read tag ys g) p j b <=>
   qi_observe t p b = qi_observe u p b)
Proof
  strip_tac >> imp_res_tac qdi_unique_parts >>
  `qdi_eval (qdr_read tag xs f) p i b = SOME (qi_tagged tag t p b)` by metis_tac[qdi_projection] >>
  `qdi_eval (qdr_read tag ys g) p j b = SOME (qi_tagged tag u p b)` by metis_tac[qdi_projection] >>
  simp[] >> metis_tac[qdi_tagged_faithful]
QED

(* The two roots may be loaded in different orders and separate images.
   An accepted cross-image registration suffices to run the selected probe
   locally and to know every structural probe with fewer navigation hops agrees. *)
Theorem qdi_registered_witness:
  IS_SOME (qc_register tag [] (xs ++ ys)) /\
  qd_load tag (set xs) [] left = SOME outL /\ MEM (t,i) outL /\
  qd_load tag (set ys) [] right = SOME outR /\ MEM (u,j) outR ==>
  (i = j <=> qi_choose t u = NONE) /\
  (i <> j ==>
    ?p b. qi_choose t u = SOME (p,b) /\
          qdi_eval (qdr_read tag xs f) p i b <> qdi_eval (qdr_read tag ys g) p j b /\
          !w c. LENGTH w < LENGTH p ==>
            qdi_eval (qdr_read tag xs f) w i c = qdi_eval (qdr_read tag ys g) w j c)
Proof
  strip_tac >> imp_res_tac qdi_registered >>
  `qc_realizes tag (set xs) (LENGTH left) t i /\ qc_realizes tag (set ys) (LENGTH right) u j` by
    metis_tac[qdi_loaded_held] >>
  `qc_realizes tag (set xs UNION set ys) (LENGTH left) t i /\
   qc_realizes tag (set xs UNION set ys) (LENGTH right) u j` by metis_tac[qdi_weaken,SUBSET_UNION] >>
  `i = j <=> t = u` by metis_tac[qc_tree_exact] >>
  `!p b. qdi_eval (qdr_read tag xs f) p i b = qdi_eval (qdr_read tag ys g) p j b <=>
         qi_observe t p b = qi_observe u p b` by metis_tac[qdi_reads_iff] >>
  simp[qi_choose_none] >> metis_tac[qi_choose_shortest]
QED
