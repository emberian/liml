Theory replyExperimentCoverFormation
Ancestors
  replyExperimentCover replyExperimentCoverSource replyAdaptive holeProtocol replyProtocolObservation replyProtocolCut replyProtocol residentCalculus
  residentConvertedTyping residentConversion requestTransport presentationAdmission
  list rich_list arithmetic pair option combin

Definition rec_scoped_def:
  rec_scoped n (RECVal v) = T /\ rec_scoped n (RECProof r k w) = T /\
  rec_scoped n (RECRead p) = rec_scoped (SUC n) p /\
  rec_scoped n (RECIf i j p q) =
    (i < n /\ rec_scoped n p /\ rec_scoped n q) /\
  rec_scoped n (RECRequire r k w p) = rec_scoped n p
End

Triviality rec_lookup_nat:
  !n i. rc_lookup (REPLICATE n RNat) i = if i < n then SOME RNat else NONE
Proof Induct >> simp[] >> Cases_on `i` >> simp[] >> rw[]
QED

Theorem rec_compiled_formation:
  !p n. rp_check_code (REPLICATE n RNat) (rec_compile p) <=> rec_scoped n p
Proof
  Induct >> simp[rec_compile_def,rec_scoped_def,rp_check_code_def,rp_checks_def,
                 cv_infer_def,cv_wft_def,rec_lookup_nat] >>
  rpt gen_tac >> TRY (metis_tac[REPLICATE]) >> rw[]
QED

(* A second reply can rule out a branch. Otherwise, after a third read the
   branch consults the FIRST reply again. Only this branch bills its fact. *)
Definition rec_remember_def:
  rec_remember v =
    RECRead (RECRead (RECIf 0 1
      (RECRead (RECIf 0 2 (RECIf 2 0 (RECRequire 4 5 6 (RECVal v)) (RECVal 7)) (RECVal 7)))
      (RECRead (RECVal 7))))
End

Theorem rec_remember_legal:
  rp_check_code [] (rec_compile (rec_remember v))
Proof EVAL_TAC
QED

Triviality rec_pair_index:
  rc_cons x (rc_cons y (rc_cons z e)) 2 = z
Proof once_rewrite_tac[arithmeticTheory.TWO] >> simp[] >>
  once_rewrite_tac[arithmeticTheory.ONE] >> simp[]
QED

Theorem rec_remember_triple:
  rpo_at cut (rpo_describe [] [] (rec_compile (rec_remember v)) [x;y;z]) =
    if x = 0 /\ y = 1 /\ z = 2 then
      if MEM (4,5,6) cut then RPOOpen (RPOResult NONE v) else RPONeeds [(4,5,6)]
    else RPOOpen (RPOResult NONE 7)
Proof
  Cases_on `x=0` >> Cases_on `y=1` >> Cases_on `z=2` >> Cases_on `MEM (4,5,6) cut` >>
  gvs[rec_remember_legal,rpo_describe_def,rec_remember_def,rec_compile_def,
      rp_walk_def,rp_step_def,rp_peek_def,rpo_at_def,rq_env_def,nub_def,
      rec_pair_index]
QED

Triviality rec_remember_all_prefixes:
  (rpo_describe [] [] (rec_compile (rec_remember v)) [] = SOME (RPOField NONE,[])) /\
  (rpo_describe [] [] (rec_compile (rec_remember v)) [x] = SOME (RPOField NONE,[])) /\
  (rpo_describe [] [] (rec_compile (rec_remember v)) [x;y] = SOME (RPOField NONE,[])) /\
  (rpo_describe [] [] (rec_compile (rec_remember v)) (x::y::z::w::tail) = NONE)
Proof
  Cases_on `x = 0` >> Cases_on `y = 1` >> Cases_on `z = 2` >>
  gvs[rec_remember_legal,rpo_describe_def,rec_remember_def,rec_compile_def,
      rp_walk_def,rp_step_def,rp_peek_def,rpo_at_def,rq_env_def,nub_def,rec_pair_index]
QED

Theorem rec_remember_discrimination:
  rpo_at cut (rpo_describe [] [] (rec_compile (rec_remember v)) xs) <>
  rpo_at cut (rpo_describe [] [] (rec_compile (rec_remember w)) xs) <=>
  xs = [0;1;2] /\ MEM (4,5,6) cut /\ v <> w
Proof
  Cases_on `xs` >> simp[rec_remember_all_prefixes] >>
  Cases_on `t` >> simp[rec_remember_all_prefixes] >>
  Cases_on `t'` >> simp[rec_remember_all_prefixes] >>
  Cases_on `t` >> simp[rec_remember_triple,rec_remember_all_prefixes] >>
  rw[] >> simp[]
QED

(* Rechecking one fact before the same residual is observationally idempotent.
   This equivalence ranges over cuts, read histories, and lexical telescopes. *)
Theorem rec_require_contraction:
  rpo_describe G vs (rec_compile (RECRequire r k v (RECRequire r k v p))) xs =
  rpo_describe G vs (rec_compile (RECRequire r k v p)) xs
Proof
  simp[rec_describe_raw,rec_compile_def,rp_check_code_def,rp_checks_def,
       cv_infer_def,hp_raw_if] >>
  Cases_on `hp_raw (rec_compile p) vs xs` >> simp[hp_push_def] >>
  PairCases_on `x` >> simp[hp_push_def,nub_def]
QED

(* A static quotient of reply values must preserve visible results and
   admission at every cut. These two residents violate the obligations
   separately. The ground field returns the same constant either way. *)
Triviality rec_echo_view:
  rpa_pin [] [] (RPRead RNat (RPReturn RNat (RVar 0))) [] ([x],[]) =
    RPOOpen (RPOResult NONE x)
Proof EVAL_TAC
QED

Theorem rec_echo_no_finite_cover:
  !tags. ~rec_covered tags (rpa_pin [] [] (RPRead RNat (RPReturn RNat (RVar 0))) [])
Proof
  gen_tac >> strip_tac >> fs[rec_covered_def] >>
  qspec_then `tags` strip_assume_tac (GEN_ALL rec_fresh_witness) >>
  first_x_assum (qspecl_then [`[x]`,`[rec_pick tags x]`,`[]`] mp_tac) >>
  simp[rec_echo_view]
QED

Triviality rec_ground_view:
  rpa_pin [] [] (RPRead (RGround (RLit 0) (RLit 0)) (RPReturn RNat (RLit 7)))
    [] ([],[(0,0,x)]) = RPOOpen (RPOField (SOME (0,0)))
Proof EVAL_TAC
QED

Theorem rec_ground_no_finite_cover:
  !tags. ~rec_covered tags
    (rpa_pin [] [] (RPRead (RGround (RLit 0) (RLit 0)) (RPReturn RNat (RLit 7))) [])
Proof
  gen_tac >> strip_tac >> fs[rec_covered_def] >>
  qspec_then `tags` strip_assume_tac (GEN_ALL rec_fresh_witness) >>
  first_x_assum (qspecl_then [`[]`,`[(0,0,x)]`,`SOME (0,0)`,`x`] mp_tac) >>
  simp[rec_ground_view]
QED
