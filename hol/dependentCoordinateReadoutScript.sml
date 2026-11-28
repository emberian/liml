Theory dependentCoordinateReadout
Ancestors
  dependentCoordinate dependentCoordinateProgram dependentCoordinateFiber
  dependentCoordinateAuthority dependentCoordinateDescent dependentFrame
  dependentFrameDemand openImage list option pair sum pred_set

(* A shared undefined read is an observable result of a partial continuation.
   The empty inverse image has no witness for even that result. *)
Datatype:
  dck_result = DCKEmpty | DCKCommon (num option)
             | DCKClash num (num option) num (num option)
End

Definition dck_scan_def:
  dck_scan project x v [] = DCKCommon v /\
  dck_scan project x v (y::ys) =
    let w = project y in
      if v = w then dck_scan project x v ys else DCKClash x v y w
End

Definition dck_classify_def:
  dck_classify project [] = DCKEmpty /\
  dck_classify project (x::xs) = dck_scan project x (project x) xs
End

Triviality dck_scan_empty:
  !xs v. dck_scan project x v xs <> DCKEmpty
Proof Induct >> simp[dck_scan_def] >> rw[]
QED

Triviality dck_scan_common:
  !xs v. dck_scan project x v xs = DCKCommon w <=>
       v = w /\ !y. MEM y xs ==> project y = v
Proof Induct >> simp[dck_scan_def] >> rw[] >> metis_tac[]
QED

Theorem dck_empty_iff:
  dck_classify project xs = DCKEmpty <=> xs = []
Proof Cases_on `xs` >> simp[dck_classify_def,dck_scan_empty]
QED

Theorem dck_common_iff:
  dck_classify project xs = DCKCommon v <=>
  xs <> [] /\ !x. MEM x xs ==> project x = v
Proof Cases_on `xs` >> simp[dck_classify_def,dck_scan_common] >> metis_tac[]
QED

Triviality dck_first_cons:
  (?agree rest. h::xs = agree ++ y::rest /\ EVERY P agree) <=>
  h = y \/ (P h /\ ?agree rest. xs = agree ++ y::rest /\ EVERY P agree)
Proof
  eq_tac >> strip_tac
  >- (Cases_on `agree` >> gvs[] >> metis_tac[])
  >- (qexists_tac `[]` >> simp[]) >>
  qexists_tac `h::agree` >> simp[]
QED

Triviality dck_scan_clash:
  !xs h r. dck_scan project h r xs = DCKClash x v y w <=>
    h = x /\ r = v /\ project y = w /\ w <> v /\
    ?agree rest. xs = agree ++ y::rest /\ EVERY (λj. project j = v) agree
Proof
  Induct >- simp[dck_scan_def] >>
  rpt gen_tac >> simp[dck_scan_def,dck_first_cons] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem dck_clash_iff:
  dck_classify project xs = DCKClash x v y w <=>
  v = project x /\ w = project y /\ v <> w /\
  ?agree rest. xs = x::(agree ++ y::rest) /\ EVERY (λj. project j = v) agree
Proof
  Cases_on `xs` >> simp[dck_classify_def,dck_scan_clash] >> metis_tac[]
QED

Theorem dck_candidate_clash:
  dck_classify project (dc_candidates ctx domain channels obs) = DCKClash x v y w ==>
  MEM x domain /\ MEM y domain /\ project x = v /\ project y = w /\ v <> w /\
  !k n. MEM (k,n) obs ==>
    dc_read ctx x channels k = SOME n /\ dc_read ctx y channels k = SOME n
Proof
  strip_tac >>
  `MEM x (dc_candidates ctx domain channels obs) /\ MEM y (dc_candidates ctx domain channels obs) /\
   project x = v /\ project y = w /\ v <> w` by
    (fs[dck_clash_iff] >> gvs[]) >>
  fs[dc_candidate_exact]
QED

Definition dck_signature_def:
  dck_signature continuation ctx respond x =
    dcp_eval continuation (respond x :: ctx x)
End

(* The complete native response is row zero of the continuation, followed
   by the candidate's actual pending-frame context. This exposes returned
   values, missing evidence and refusal to the same authored observer. *)
Definition dck_respond_def:
  dck_respond fs n tape mode sel old fresh donors seams vs start pre post l r w B x =
    df_run 3 n tape mode sel old fresh donors seams fs vs start pre post l r w x B
End

(* Modern measurement evidence guards the entire sealed fiber. Old ticket
   and callback evidence is evaluated inside each candidate response. *)
Definition dck_gate_def:
  dck_gate valid image obs fs =
    if ~valid then SOME [0n] else
      let missing = df_missing fs (dc_observation_facts image obs) in
        if NULL missing then NONE else SOME (df_facts_report missing)
End

Definition dck_read_def:
  dck_read continuation img domain channels history obs fs n tape mode sel old fresh donors seams
           vs start pre post l r w B =
    let valid = (channels <> [] /\ dc_chart_ok domain channels obs /\
          df_prepare 3 n tape mode sel old fresh donors seams vs start pre post l r w B = [1]) in
    case dck_gate valid img obs fs of
      SOME refusal => INL refusal
    | NONE =>
      let ctx = dc_context n tape mode sel vs history;
          respond = dck_respond fs n tape mode sel old fresh donors seams vs start pre post l r w B
      in INR (dck_classify (dck_signature continuation ctx respond)
                           (dc_candidates ctx domain channels obs))
End

Theorem dck_read_exact:
  let ctx = dc_context n tape mode sel vs history;
      respond = dck_respond fs n tape mode sel old fresh donors seams vs start pre post l r w B
  in
  (dck_read continuation img domain channels history obs fs n tape mode sel old fresh donors seams
       vs start pre post l r w B = INR verdict <=>
   channels <> [] /\ dc_chart_ok domain channels obs /\
   df_prepare 3 n tape mode sel old fresh donors seams vs start pre post l r w B = [1] /\
   set (dc_observation_facts img obs) SUBSET set fs /\
   dck_classify (dck_signature continuation ctx respond)
       (dc_candidates ctx domain channels obs) = verdict)
Proof
  simp[dck_read_def,dck_gate_def,LET_THM,NULL_EQ,df_missing_empty] >>
  rw[] >> metis_tac[]
QED

Theorem dck_read_common:
  let ctx = dc_context n tape mode sel vs history;
      candidates = dc_candidates ctx domain channels obs;
      respond = dck_respond fs n tape mode sel old fresh donors seams vs start pre post l r w B
  in
  (dck_read continuation img domain channels history obs fs n tape mode sel old fresh donors seams
       vs start pre post l r w B = INR (DCKCommon v) <=>
   channels <> [] /\ dc_chart_ok domain channels obs /\
   df_prepare 3 n tape mode sel old fresh donors seams vs start pre post l r w B = [1] /\
   set (dc_observation_facts img obs) SUBSET set fs /\
   candidates <> [] /\ !x. MEM x candidates ==> dcp_eval continuation (respond x :: ctx x) = v)
Proof
  simp[SIMP_RULE bool_ss [LET_THM] dck_read_exact,dck_common_iff,dck_signature_def,LET_THM]
QED

Triviality dck_only_old_missing:
  set modern SUBSET set fs ==> df_missing fs (modern ++ needs) = df_missing fs needs
Proof
  simp[df_missing_def,nub_append,FILTER_APPEND_DISTRIB,FILTER_EQ_NIL,EVERY_MEM,
       MEM_FILTER,MEM_nub,SUBSET_DEF] >> metis_tac[]
QED

(* A singleton recovers every field of the actual opcode-34 return. This
   includes missing-fact reports when its old reply lost its authority. *)
Theorem dck_singleton_native:
  let ctx = dc_context n tape mode sel vs history;
      native = dc_serve 1 img ns domain channels history obs fs n tape mode sel old fresh
         donors seams vs start pre post l r w B in
  channels <> [] /\ dc_chart_ok domain channels obs /\
  df_prepare 3 n tape mode sel old fresh donors seams vs start pre post l r w B = [1] /\
  set (dc_observation_facts img obs) SUBSET set fs /\
  dc_candidates ctx domain channels obs = [x] ==>
  dck_read continuation img domain channels history obs fs n tape mode sel old fresh donors seams
         vs start pre post l r w B = INR (DCKCommon (dcp_eval continuation (native :: ctx x)))
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  `df_missing fs (dc_observation_facts img obs ++
     df_required 3 mode sel old fresh donors seams vs start pre post l r w x B) =
     df_missing fs (df_required 3 mode sel old fresh donors seams vs start pre post l r w x B)`
    by metis_tac[dck_only_old_missing] >>
  fs[dc_chart_ok_def] >>
  simp[dc_serve_def,dc_chart_ok_def,dc_answer_def,LET_THM,dck_read_def,dck_gate_def,
       dck_signature_def,dck_classify_def,dck_scan_def,df_missing_empty,NULL_EQ,dck_respond_def] >>
  rw[] >> gvs[df_run_def,LET_THM,NULL_EQ,df_missing_empty]
QED

Theorem dck_native_field =
  SIMP_RULE (srw_ss()) [LET_THM,dcp_eval_def,oi_fetch_def]
    (Q.INST [`continuation` |-> `DCPField 0 slot`] dck_singleton_native)

(* The same sealed constant measurement is consistent with both old replies.
   Row zero contains df_run's unabridged response; its field 8 is the actual
   old reply, and its field 0 identifies a live receipt or a missing fact. *)
Definition dck_erased_def:
  dck_erased k img oldFacts =
    dck_read k img [200;201] [(21,DCPConst 5)] [] [(21,5)]
      (dc_observation_facts img [(21,5)] ++ oldFacts)
      1 [13;13;0;0;1;100;100] 1 9 [(9,[],RVar 2)] [] [] [] [] F [] []
      (RLit 13) (RLit 13) 100 RNat
End

Theorem dck_erased_readouts:
  let full = [(0n,13n,100n);(2,13,200);(2,13,201)];
      revoked = [(0n,13n,100n);(2,13,200)]
  in dck_erased (DCPConst 42) img full = INR (DCKCommon (SOME 42)) /\
     dck_erased (DCPField 0 8) img full = INR (DCKClash 200 (SOME 200) 201 (SOME 201)) /\
     dck_erased (DCPField 0 0) img revoked = INR (DCKClash 200 (SOME 1) 201 (SOME 6)) /\
     dck_erased DCPFail img revoked = INR (DCKCommon NONE)
Proof
  simp[dck_erased_def,LET_THM,dc_observation_facts_def] >>
  EVAL_TAC
QED
