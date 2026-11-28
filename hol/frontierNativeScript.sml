Theory frontierNative
Ancestors
  frontierReplay
  requestGrowthExtension requestGrowthQuotient requestGrowthReceipt requestGrowth
  requestGrowthLaws requestGrowthSeam requestTicketComposition requestTicketMoveLaws requestTicketMove requestTransport
  residentReduction residentConvertedReduction residentChecker residentCalculus
  list alist pred_set pair option arithmetic

(* A question carries the presentation and the suspended open code from the
   actual worker. A later question may be chosen from the full earlier word. *)
Datatype:
  afn_family = <| old_rows : (num # bool list # rc_term) list ;
                  new_cases : num list ;
                  donor_rows : (num # bool list # rc_term) list ;
                  overlaps : (num # num) list |>
End

Datatype:
  afn_question = <| family : afn_family ; new_side : bool ; case_number : num ;
                    locals : num list ; start_port : bool ;
                    prefix_word : bool list ; suffix_word : bool list ;
                    source_key : rc_term ; target_key : rc_term ;
                    warrant_number : num ; reply_number : num ;
                    result_type : rc_ty |>
End

Definition afn_execute_def:
  afn_execute fs q m =
    rg_run m q.case_number q.family.old_rows q.family.new_cases
      q.family.donor_rows q.family.overlaps fs q.locals q.start_port
      q.prefix_word q.suffix_word q.source_key q.target_key
      q.warrant_number q.reply_number q.result_type
End

(* This interface promises the whole family has passed its planner, and
   returns the receipt from its requested branch. *)
Definition afn_read_def:
  afn_read fs q = if afn_execute fs q 0 = [1] then
     SOME (afn_execute fs q (if q.new_side then 2 else 1)) else NONE
End

Definition afn_type_facts_def[simp]:
  afn_type_facts RNat = [] /\
  afn_type_facts (RGround a b) = rc_facts a ++ rc_facts b
End

Definition afn_family_facts_def:
  afn_family_facts q = rc_facts q.source_key ++ rc_facts q.target_key ++
    afn_type_facts q.result_type ++
    FLAT (MAP (λrow. rc_facts (SND (SND row)))
              (q.family.old_rows ++ q.family.donor_rows))
End

(* Field positions are the native successful receipt ABI:
   tag, key, source and destination port, clock, two warrants, two replies, result. *)
Definition afn_endpoint_facts_def:
  afn_endpoint_facts (r:num list) =
    [(EL 2 r, EL 1 r, EL 5 r); (2 + EL 2 r, EL 1 r, EL 7 r);
     (EL 3 r, EL 1 r, EL 6 r); (2 + EL 3 r, EL 1 r, EL 8 r)]
End

Definition afn_success_def:
  afn_success r <=> ?k s d c w u a b v. r = [1n;k;s;d;c;w;u;a;b;v]
End

Definition afn_demand_def:
  afn_demand (q,r) = afn_family_facts q ++ afn_endpoint_facts r
End

Triviality afn_supported:
  rc_supported (rc_admits gs) t <=> set (rc_facts t) SUBSET set gs
Proof
  simp[rc_supported_def,rc_admits_def,SUBSET_DEF,FORALL_PROD]
QED

Triviality afn_supported_type:
  cv_supported_type (rc_admits gs) B <=> set (afn_type_facts B) SUBSET set gs
Proof
  Cases_on `B` >> simp[cv_supported_type_def,afn_supported,SUBSET_DEF] >>
  metis_tac[]
QED

Theorem afn_family_support:
  rg_family_demands gs q.source_key q.target_key q.result_type
    (q.family.old_rows ++ q.family.donor_rows) <=>
  set (afn_family_facts q) SUBSET set gs
Proof
  simp[rg_family_demands_def,afn_supported,afn_supported_type,
       afn_family_facts_def,SUBSET_DEF,EVERY_MEM,MEM_FLAT,MEM_MAP] >>
  metis_tac[]
QED

Triviality afn_endpoint_support:
  rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1 <=>
  set (afn_endpoint_facts [1;k;src;dst;c;w0;w1;a0;a1;v]) SUBSET set gs
Proof simp[afn_endpoint_facts_def,rq_supported_def,rc_admits_def] >> metis_tac[]
QED

Triviality afn_served:
  (m = 1 \/ m = 2) /\ afn_execute fs q 0 = [1] /\
  afn_execute fs q m = [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  ((afn_execute gs q 0 = [1] /\ afn_execute gs q m = [1;k;src;dst;c;w0;w1;a0;a1;v]) <=>
   set (afn_demand (q,[1;k;src;dst;c;w0;w1;a0;a1;v])) SUBSET set gs)
Proof
  pure_rewrite_tac[afn_execute_def,afn_demand_def,LIST_TO_SET_APPEND,UNION_SUBSET,
             GSYM afn_family_support,GSYM afn_endpoint_support] >>
  metis_tac[rg_plan_cut_recheck,rg_partial_def,rg_ready_receipt_recheck]
QED

Theorem afn_one_receipt:
  afn_success r /\ afn_read fs q = SOME r ==>
  ((afn_read gs q = SOME r) <=> set (afn_demand (q,r)) SUBSET set gs)
Proof
  rw[afn_success_def] >> Cases_on `q.new_side` >>
  fs[afn_read_def] >> metis_tac[afn_served]
QED

(* The selected branch always runs its own code. Only selecting a fresh
   branch compares its code with the old rows incident to that case. *)
Definition fn_selected_bodies_def:
  fn_selected_bodies mode i old donors seams =
    case ALOOKUP (if mode = 1n then old else donors) i of
      NONE => []
    | SOME row => SND row :: (if mode = 1 then []
                              else MAP SND (rg_incident old seams i))
End

Triviality fns_bad_success:
  ((case rg_first_bad p xs of
      NONE => answer | SOME (i,j) => [4n;i;j]) = 1::k::tail) <=>
  EVERY p xs /\ answer = 1::k::tail
Proof
  Cases_on `rg_first_bad p xs` >> simp[GSYM rg_first_bad_none] >>
  PairCases_on `x` >> simp[]
QED

Triviality fns_old:
  ALOOKUP old i = SOME (clock,body) ==>
  (rg_run 1 i old fresh ds ss fs vs s pre post l r w a B = 1::k::tail <=>
   rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\
   rq_move fs vs s pre (post ++ clock) l r w a body B = 1::k::tail)
Proof
  strip_tac >> Cases_on `rg_shape old fresh ds ss` >> Cases_on `rg_keys fs vs l r B` >>
  simp[rg_run_def,rg_resume_def,LET_THM]
QED

Triviality fns_fresh:
  ALOOKUP ds i = SOME (clock,body) ==>
  (rg_run 2 i old fresh ds ss fs vs s pre post l r w a B = 1::k::tail <=>
   rg_shape old fresh ds ss /\ rg_keys fs vs l r B /\ MEM i fresh /\
   rg_body_ok fs vs l B body /\
   EVERY (\row. rg_seam_ok fs vs l B row (clock,body)) (rg_incident old ss i) /\
   rq_move fs vs s pre (post ++ clock) l r w a body B = 1::k::tail)
Proof
  strip_tac >> simp[rg_run_def,rg_fresh_def,LET_THM] >>
  Cases_on `rg_shape old fresh ds ss` >> simp[] >>
  Cases_on `rg_keys fs vs l r B` >> simp[] >>
  Cases_on `MEM i fresh` >> simp[] >>
  Cases_on `rg_body_ok fs vs l B body` >>
  simp[fns_bad_success,rg_resume_def] >>
  drule_all rg_selected_incidence >>
  disch_then (qspec_then `rg_seam_ok fs vs l B` mp_tac) >> simp[]
QED

Triviality fns_seams_recheck:
  EVERY (\row. rg_seam_ok fs vs l B row candidate) rows /\
  rc_supported (rc_admits gs) l /\ cv_supported_type (rc_admits gs) B /\
  rc_supported (rc_admits gs) (SND candidate) ==>
  (EVERY (\row. rg_seam_ok gs vs l B row candidate) rows <=>
   EVERY (rc_supported (rc_admits gs)) (MAP SND rows))
Proof
  simp[EVERY_MEM,MEM_MAP] >> metis_tac[rg_seam_recheck]
QED

(* Exact even if a different donor is absent, ill-typed or in conflict. *)
Theorem fn_selected_cut:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh ds ss fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  (rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
     [1;k;src;dst;c;w0;w1;a0;a1;v] <=>
   rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1 /\
   rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
   cv_supported_type (rc_admits gs) B /\
   EVERY (rc_supported (rc_admits gs)) (fn_selected_bodies mode i old ds ss))
Proof
  disch_then (fn h => strip_assume_tac (MATCH_MP rg_selected_receipt h) >>
                      assume_tac (CONJUNCT1 h) >> assume_tac (CONJUNCT2 h)) >>
  Cases_on `mode = 1` >> gvs[] >>
  qpat_x_assum `ALOOKUP _ _ = SOME _` (fn h =>
    full_simp_tac (srw_ss()) [fn_selected_bodies_def,h,MATCH_MP fns_old h,MATCH_MP fns_fresh h]) >>
  TRY (drule rg_keys_recheck >> disch_then (qspec_then `gs` assume_tac)) >>
  TRY (drule rg_body_recheck >> disch_then (qspec_then `gs` assume_tac)) >>
  drule rq_move_cut_recheck >> disch_then (qspec_then `gs` assume_tac) >>
  asm_rewrite_tac[] >> metis_tac[fns_seams_recheck,SND]
QED

(* The first invalidated incident old branch has a different wire response
   from a revoked endpoint. Preserve the order of the archived seam list. *)
Definition fn_incident_alive_def:
  fn_incident_alive gs old selected seam <=>
    SND seam <> selected \/
    case ALOOKUP old (FST seam) of
      NONE => F | SOME row => rc_supported (rc_admits gs) (SND row)
End

Definition fn_reaudit_def:
  fn_reaudit gs mode i old ds ss l r B k src dst c w0 w1 a0 a1 v =
    case ALOOKUP (if mode = 1n then old else ds) i of NONE => [0n]
    | SOME row =>
        if rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
           cv_supported_type (rc_admits gs) B /\ rc_supported (rc_admits gs) (SND row)
        then
          case (if mode = 1 then NONE else rg_first_bad (fn_incident_alive gs old i) ss) of
            SOME (j,k') => [4;j;k']
          | NONE => if rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1
                    then [1;k;src;dst;c;w0;w1;a0;a1;v] else [0]
        else [0]
End

Triviality fnf_first_cong:
  !ss. (!s. MEM s ss ==> (p s <=> q s)) ==> rg_first_bad p ss = rg_first_bad q ss
Proof
  Induct >> simp[rg_first_bad_def] >> rpt strip_tac >>
  `p h = q h` by metis_tac[] >> simp[] >> metis_tac[]
QED

Triviality fnf_compare:
  ALOOKUP ds i = SOME row /\
  EVERY (\s. SND s <> i \/ rg_agrees (rg_seam_ok fs vs l B) old ds s) ss /\
  rc_supported (rc_admits gs) l /\ cv_supported_type (rc_admits gs) B /\
  rc_supported (rc_admits gs) (SND row) ==>
  rg_first_bad (\s. SND s <> i \/ rg_agrees (rg_seam_ok gs vs l B) old ds s) ss =
  rg_first_bad (fn_incident_alive gs old i) ss
Proof
  simp[EVERY_MEM] >> strip_tac >> irule fnf_first_cong >>
  rpt strip_tac >> simp[fn_incident_alive_def] >>
  Cases_on `SND s = i` >> simp[] >>
  `rg_agrees (rg_seam_ok fs vs l B) old ds s` by metis_tac[] >>
  fs[rg_agrees_def] >> Cases_on `ALOOKUP old (FST s)` >> fs[] >>
  gvs[] >> metis_tac[rg_seam_recheck]
QED

Triviality fnf_move_result:
  rq_move fs vs s pre post l r w a body B = words /\ words <> [0] ==>
  rq_move gs vs s pre post l r w a body B = words \/
  rq_move gs vs s pre post l r w a body B = [0]
Proof simp[rq_move_def,LET_THM] >> rw[]
QED

Triviality fnf_move:
  rq_move fs vs s pre post l r w a body B = [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rq_move gs vs s pre post l r w a body B =
    if rq_supported gs src k w0 a0 /\ rq_supported gs dst k w1 a1 /\
       rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
       cv_supported_type (rc_admits gs) B /\ rc_supported (rc_admits gs) body
    then [1;k;src;dst;c;w0;w1;a0;a1;v] else [0]
Proof
  strip_tac >> drule rq_move_cut_recheck >> disch_then (qspec_then `gs` assume_tac) >>
  drule (REWRITE_RULE [GSYM AND_IMP_INTRO] fnf_move_result) >>
  simp[] >> disch_then (qspec_then `gs` mp_tac) >> rw[] >> fs[]
QED

Triviality fnf_fresh_premises:
  ALOOKUP ds i = SOME row /\
  rg_fresh body ok resume i old fresh ds ss = 1::k::tail ==>
  MEM i fresh /\ body (SND row) /\
  EVERY (\s. SND s <> i \/ rg_agrees ok old ds s) ss
Proof
  rw[rg_fresh_def] >> gvs[] >> BasicProvers.every_case_tac >> gvs[GSYM rg_first_bad_none]
QED

Theorem fn_selected_reaudit:
  (mode = 1 \/ mode = 2) /\
  rg_run mode i old fresh ds ss fs vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  rg_run mode i old fresh ds ss gs vs s pre post l r w a B =
  fn_reaudit gs mode i old ds ss l r B k src dst c w0 w1 a0 a1 v
Proof
  disch_then (fn h => strip_assume_tac (MATCH_MP rg_selected_receipt h) >>
                      assume_tac (CONJUNCT1 h) >> assume_tac (CONJUNCT2 h)) >>
  Cases_on `mode = 1` >> gvs[] >>
  qpat_x_assum `rg_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o SIMP_RULE (srw_ss()) [rg_run_def,LET_THM]) >>
  Cases_on `rg_shape old fresh ds ss` >> simp[] >>
  Cases_on `rg_keys fs vs l r B` >> simp[] >>
  strip_tac >> drule rg_keys_recheck >> disch_then (qspec_then `gs` assume_tac) >>
  drule fnf_move >> disch_then (qspec_then `gs` assume_tac) >>
  simp[rg_run_def,LET_THM,fn_reaudit_def,rg_resume_def] >>
  TRY (rw[] >> fs[] >> NO_TAC) >>
  drule_all fnf_fresh_premises >> simp_tac (srw_ss()) [SND] >> strip_tac >>
  drule rg_body_recheck >> disch_then (qspec_then `gs` assume_tac) >>
  Cases_on `rc_supported (rc_admits gs) l /\ rc_supported (rc_admits gs) r /\
           cv_supported_type (rc_admits gs) B /\ rc_supported (rc_admits gs) body` >>
  simp[rg_fresh_def,rg_resume_def] >> TRY (fs[] >> metis_tac[]) >>
  `rg_first_bad (\s. SND s = i ==> rg_agrees (rg_seam_ok gs vs l B) old ds s) ss =
   rg_first_bad (fn_incident_alive gs old i) ss` by
    (irule (SIMP_RULE (srw_ss()) [] fnf_compare) >> simp[] >> metis_tac[]) >>
  simp[]
QED

(* A branch-only read can run with other holes still open. Its finite
   dependence includes the old callbacks meeting this particular fresh
   case. A whole-family read also accounts for every unselected callback. *)
Datatype:
  afn_observation = AFNWhole afn_question | AFNSelected afn_question
End

Definition afn_mode_def:
  afn_mode q = if q.new_side then 2n else 1
End

Definition afn_selected_facts_def:
  afn_selected_facts q = rc_facts q.source_key ++ rc_facts q.target_key ++
    afn_type_facts q.result_type ++
    FLAT (MAP rc_facts (fn_selected_bodies (afn_mode q) q.case_number
              q.family.old_rows q.family.donor_rows q.family.overlaps))
End

Definition afn_observe_def:
  afn_observe fs (AFNWhole q) = afn_read fs q /\
  afn_observe fs (AFNSelected q) = SOME (afn_execute fs q (afn_mode q))
End

Definition afn_require_def:
  afn_require (AFNWhole q,r) = afn_demand (q,r) /\
  afn_require (AFNSelected q,r) = afn_selected_facts q ++ afn_endpoint_facts r
End

Triviality afn_selected_support:
  rc_supported (rc_admits gs) q.source_key /\ rc_supported (rc_admits gs) q.target_key /\
  cv_supported_type (rc_admits gs) q.result_type /\
  EVERY (rc_supported (rc_admits gs))
    (fn_selected_bodies (afn_mode q) q.case_number q.family.old_rows
       q.family.donor_rows q.family.overlaps) <=>
  set (afn_selected_facts q) SUBSET set gs
Proof
  simp[afn_selected_facts_def,afn_supported,afn_supported_type,SUBSET_DEF,
       EVERY_MEM,MEM_FLAT,MEM_MAP] >> metis_tac[]
QED

Triviality afn_selected_recheck:
  afn_success r /\ afn_execute fs q (afn_mode q) = r ==>
  ((afn_execute gs q (afn_mode q) = r) <=>
   set (afn_selected_facts q ++ afn_endpoint_facts r) SUBSET set gs)
Proof
  pure_rewrite_tac[afn_success_def,GSYM AND_IMP_INTRO] >>
  disch_then (REPEAT_TCL CHOOSE_THEN SUBST1_TAC) >>
  pure_rewrite_tac[afn_execute_def,LIST_TO_SET_APPEND,UNION_SUBSET,
                   GSYM afn_endpoint_support,GSYM afn_selected_support] >>
  Cases_on `q.new_side` >> fs[afn_mode_def] >> metis_tac[fn_selected_cut]
QED

Theorem afn_observe_one:
  afn_success r /\ afn_observe fs q = SOME r ==>
  ((afn_observe gs q = SOME r) <=> set (afn_require (q,r)) SUBSET set gs)
Proof
  Cases_on `q` >> pure_rewrite_tac[afn_observe_def,afn_require_def,SOME_11] >>
  metis_tac[afn_one_receipt,afn_selected_recheck]
QED

(* Each event brings its own historical observation. Different events may
   come from different cuts and be supplied by different vats. *)
Definition afn_attested_def:
  afn_attested read tape <=>
    !q r. MEM (q,r) tape ==> afn_success r /\ ?past. read past q = SOME r
End

Definition afn_profile_def:
  afn_profile demand tape = FLAT (MAP demand tape)
End

Theorem afn_profile_mem:
  MEM f (afn_profile demand tape) <=> ?q r. MEM (q,r) tape /\ MEM f (demand (q,r))
Proof simp[afn_profile_def,MEM_FLAT,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem afn_trace_recheck:
  (!q r fs gs. afn_success r /\ read fs q = SOME r ==>
    ((read gs q = SOME r) <=> set (demand (q,r)) SUBSET set gs)) /\
  afn_attested read tape ==>
  ((!q r. MEM (q,r) tape ==> read gs q = SOME r) <=>
   set (afn_profile demand tape) SUBSET set gs)
Proof
  simp[afn_attested_def,SUBSET_DEF,afn_profile_mem] >> metis_tac[]
QED

(* Adaptation is unconstrained: the control can inspect every field, choose
   its next request presentation from the whole word, defer, or loop. Replay
   and every demand result below concern finite suspended prefixes. *)
Theorem afn_adaptive_recheck:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape ==>
  (af_run step (afn_observe gs) start tape stop <=>
    set (afn_profile afn_require tape) SUBSET set gs)
Proof
  simp[af_run_def,af_valid_mem] >> metis_tac[afn_trace_recheck,afn_observe_one]
QED

Theorem afn_smallest_profile:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape ==>
  ((!gs. set candidate SUBSET set gs ==> af_run step (afn_observe gs) start tape stop) <=>
    set (afn_profile afn_require tape) SUBSET set candidate)
Proof
  strip_tac >> eq_tac
  >- (disch_then (qspec_then `candidate` mp_tac) >> simp[] >>
      metis_tac[afn_adaptive_recheck])
  >> metis_tac[SUBSET_TRANS,afn_adaptive_recheck]
QED

Theorem afn_rehydrate:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape ==>
  af_run step (afn_observe (afn_profile afn_require tape)) start tape stop
Proof metis_tac[afn_adaptive_recheck,SUBSET_REFL]
QED

Theorem afn_revoke_any_demand:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape /\
  MEM f (afn_profile afn_require tape) ==>
  ~af_run step (afn_observe (FILTER (λx. x <> f) gs)) start tape stop
Proof
  strip_tac >> simp[afn_adaptive_recheck] >> simp[SUBSET_DEF,MEM_FILTER] >>
  metis_tac[]
QED

(* Once the target establishes its current local evidence, the missing
   ground witnesses form the unique least additional requirement. *)
Definition afn_missing_def:
  afn_missing here tape = FILTER (λf. ~MEM f here) (afn_profile afn_require tape)
End

Theorem afn_exact_donation:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape ==>
  (af_run step (afn_observe (here ++ offer)) start tape stop <=>
    set (afn_missing here tape) SUBSET set offer)
Proof
  strip_tac >> simp[afn_adaptive_recheck,afn_missing_def,SUBSET_DEF,MEM_FILTER] >>
  metis_tac[]
QED

(* Shards are addressed. A copy on a vat with the wrong authority does not
   discharge a demand even if the three numeric fields are identical. *)
Definition afn_shards_def:
  afn_shards owns shards = FLAT (MAP (λ(i,fs). FILTER (λf. owns f = i) fs) shards)
End

Theorem afn_shards_mem:
  MEM f (afn_shards owns shards) <=> ?fs. MEM (owns f,fs) shards /\ MEM f fs
Proof
  Induct_on `shards` >- simp[afn_shards_def] >> gen_tac >> Cases_on `h` >>
  fs[afn_shards_def,MEM_FILTER] >> metis_tac[]
QED

Theorem afn_vat_cover:
  af_control step start tape = SOME stop /\ afn_attested afn_observe tape ==>
  (af_run step (afn_observe (afn_shards owns shards)) start tape stop <=>
   !f. MEM f (afn_profile afn_require tape) ==>
        ?fs. MEM (owns f,fs) shards /\ MEM f fs)
Proof
  strip_tac >> simp[afn_adaptive_recheck,SUBSET_DEF,afn_shards_mem]
QED
