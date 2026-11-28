Theory replyExperimentCoverSource
Ancestors
  replyExperimentCover holeProtocol replyProtocolObservation replyProtocolCut replyProtocol
  residentCalculus requestTransport presentationAdmission list rich_list
  pred_set pair option combin

(* Replies may steer a branch at any lexical depth. A guard can demand
   evidence even when the alternatives return identical values. *)
Datatype:
  rec_prog = RECVal num | RECProof num num num | RECRead rec_prog
           | RECIf num num rec_prog rec_prog | RECRequire num num num rec_prog
End

Definition rec_compile_def:
  rec_compile (RECVal n) = RPReturn RNat (RLit n) /\
  rec_compile (RECProof r k w) =
    RPReturn (RGround (RLit r) (RLit k)) (RKnown r k w) /\
  rec_compile (RECRead p) = RPRead RNat (rec_compile p) /\
  rec_compile (RECIf i c p q) = RPIf (RVar i) (RLit c) (rec_compile p) (rec_compile q) /\
  rec_compile (RECRequire r k w p) =
    RPIf (RLet (RKnown r k w) (RLit 0)) (RLit 0) (rec_compile p) (rec_compile p)
End

Definition rec_support_def:
  rec_support (RECVal n) = [] /\
  rec_support (RECProof r k w) = [] /\
  rec_support (RECRead p) = rec_support p /\
  rec_support (RECIf i c p q) = c::(rec_support p ++ rec_support q) /\
  rec_support (RECRequire r k w p) = rec_support p
End

Theorem rec_class_self[simp]:
  rec_equal alphabet x x
Proof simp[rec_equal_def]
QED

Theorem rec_class_env:
  !vs ws i. LIST_REL (rec_equal alphabet) vs ws ==>
    rec_equal alphabet (rq_env vs i) (rq_env ws i)
Proof
  Induct >> simp[rq_env_def] >> rw[] >> Cases_on `i` >> simp[rq_env_def]
QED

Theorem rec_related_null[local]:
  LIST_REL R xs ys ==> NULL xs = NULL ys
Proof Cases_on `xs` >> Cases_on `ys` >> simp[]
QED

Theorem rec_raw_classes:
  !p alphabet vs ws xs ys.
    set (rec_support p) SUBSET set alphabet /\
    LIST_REL (rec_equal alphabet) vs ws /\ LIST_REL (rec_equal alphabet) xs ys ==>
    hp_raw (rec_compile p) vs xs = hp_raw (rec_compile p) ws ys
Proof
  Induct
  >- (simp[rec_support_def,rec_compile_def,hp_raw_return] >>
      metis_tac[rec_related_null])
  >- (simp[rec_support_def,rec_compile_def,hp_raw_return] >>
      metis_tac[rec_related_null])
  >- (rpt gen_tac >> Cases_on `xs` >> Cases_on `ys` >>
      simp[rec_support_def,rec_compile_def,hp_raw_read] >>
      metis_tac[LIST_REL_def])
  >- (simp[rec_support_def,rec_compile_def,hp_raw_if] >> rpt strip_tac >>
      BasicProvers.every_case_tac >> fs[] >>
      metis_tac[rec_class_env,rec_equal_def])
  >> simp[rec_support_def,rec_compile_def,hp_raw_if] >> metis_tac[]
QED

Theorem rec_describe_raw:
  rpo_describe G e p xs =
    if rp_check_code G p then OPTION_MAP (λ(h,ds). (h,nub ds)) (hp_raw p e xs)
    else NONE
Proof
  rw[rpo_describe_def,hp_raw_def] >>
  Cases_on `rp_walk (p,e) xs` >> simp[] >> PairCases_on `x` >> simp[] >>
  pairarg_tac >> simp[]
QED

Theorem rec_history_classes:
  set (rec_support p) SUBSET set alphabet /\
  LIST_REL (rec_equal alphabet) xs ys ==>
  rpo_describe G env (rec_compile p) (past ++ xs) =
  rpo_describe G env (rec_compile p) (past ++ ys)
Proof
  strip_tac >>
  `LIST_REL (rec_equal alphabet) env env` by simp[LIST_REL_refl] >>
  `LIST_REL (rec_equal alphabet) (past ++ xs) (past ++ ys)` by
    (irule LIST_REL_APPEND_suff >> simp[LIST_REL_refl]) >>
  imp_res_tac (Q.SPECL [`p`,`alphabet`,`env`,`env`,`past ++ xs`,`past ++ ys`]
    rec_raw_classes) >> simp[rec_describe_raw]
QED

Theorem rec_push_field[local]:
  hp_push facts res = SOME (RPOField a,ds) ==>
  ?es. res = SOME (RPOField a,es)
Proof
  Cases_on `res` >> simp[hp_push_def] >> PairCases_on `x` >>
  simp[hp_push_def] >> metis_tac[]
QED

Theorem rec_raw_field_address:
  !p env xs a ds. hp_raw (rec_compile p) env xs = SOME (RPOField a,ds) ==> a = NONE
Proof
  Induct
  >- (simp[rec_compile_def,hp_raw_return] >> rpt gen_tac >> rw[])
  >- (simp[rec_compile_def,hp_raw_return] >> rpt gen_tac >> rw[])
  >- (rpt gen_tac >> Cases_on `xs` >> simp[rec_compile_def,hp_raw_read] >>
      metis_tac[rec_push_field])
  >- (simp[rec_compile_def,hp_raw_if] >> rpt gen_tac >>
      BasicProvers.every_case_tac >> metis_tac[rec_push_field])
  >> simp[rec_compile_def,hp_raw_if] >> metis_tac[rec_push_field]
QED

Theorem rec_field_address:
  rpo_describe G env (rec_compile p) xs = SOME (RPOField a,ds) ==> a = NONE
Proof
  rw[rec_describe_raw] >> gvs[AllCaseEqs()] >> pairarg_tac >> gvs[] >>
  metis_tac[rec_raw_field_address]
QED
