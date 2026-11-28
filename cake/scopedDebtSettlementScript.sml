Theory scopedDebtSettlement
Ancestors scopedDebtAdmission scopedDebtCandle scopedFamilyExecution scopedReplyFamily
          scopedOperationProgram receiptExchange receiptCells commonWitness list alist pair pred_set

(* A job is interpreted under the receiver's scope and current rules. The
   selected positions belong to the complete ordered list of reached cases. *)
Definition sst_leaf_def:
  sst_leaf verify scope rules slots (r,k,w) job <=>
    ?table. rules (r,k) = SOME table /\
      MAP FST job.cases = sdp_ids slots (r,k,w) /\
      EVERY (λ(id,ws). ALOOKUP table id = SOME ws) job.cases /\
      job.scope = scope (r,k,w) /\ job.candidate = w /\ job.cases <> [] /\
      valid_picks w job.selections job.cases /\
      verify (scope (r,k,w)) job.cases w job.selections job.proof_id
End

Theorem sst_authorized:
  !g. sdp_authorized (sdc_valid verify) scope rules slots g job <=>
      sst_leaf verify scope rules slots g job
Proof
  gen_tac >> PairCases_on `g` >>
  simp[sdp_authorized_def,sdc_valid_exact,sdp_rows_exact,sst_leaf_def,
       common_decision_exact] >>
  metis_tac[valid_picks_sound,common_value_exact]
QED

(* The supplied job cannot discard or reorder a second row even when the
   same ground appears repeatedly in the parked telescope. *)
Theorem sst_case_obligations:
  sdp_authorized (sdc_valid verify) scope rules slots (r,k,w) job ==>
  MAP FST job.cases = sdp_ids slots (r,k,w) /\
  !id ws. MEM (id,ws) job.cases ==> MEM w ws
Proof
  simp[sdp_authorized_def,sdp_rows_exact] >> rpt strip_tac >>
  imp_res_tac sdc_scope_and_rules_pinned >> gvs[] >> metis_tac[]
QED

(* Successful coverage of every debt uses one transcript per missing triple.
   When several cases reach the same triple their rows all belong to that
   one job. Existing facts require no offer. *)
Theorem sst_paid_exact:
  sfe_report fs edition q row journal = SFWait slots missing ==>
  ((?now. sdp_run (sdc_valid verify) scope rules slots fs offers = SOME now /\
          sfe_report now edition q row journal = SFPaid slots) <=>
   ALL_DISTINCT (MAP FST offers) /\ set (MAP FST offers) = set missing /\
   EVERY (λ(g,job). sst_leaf verify scope rules slots g job) offers)
Proof
  simp[sfe_report_exact,GSYM sst_authorized] >> metis_tac[sdp_release_iff]
QED

(* Every admitted partial batch changes exactly the funded command-17
   answers. Any still-missing cases remain attached to the same parked call. *)
Theorem sst_partial:
  sfe_report fs edition q row journal = SFWait slots missing /\
  sdp_run (sdc_valid verify) scope rules slots fs offers = SOME now ==>
    (!g. sfe_ground now g <=> sfe_ground fs g \/ MEM g (MAP FST offers)) /\
    sf_holes now slots = FILTER (λg. ~MEM g (MAP FST offers)) missing /\
    (sfe_report now edition q row journal = SFPaid slots <=>
     set missing = set (MAP FST offers))
Proof
  simp[sfe_report_exact,sfe_ground_exact] >>
  strip_tac >> imp_res_tac sdp_parked_batch >> fs[sdp_run_exact]
QED

(* The second case reads the previous admitted reply. Here it chooses the
   same fact as the first case, while keeping its own label and alternatives. *)
Definition sst_pair_slots_def:
  sst_pair_slots = [(3n,4n,8n,7n);(8,4,8,7)]
End
Definition sst_table_def:
  sst_table = [(3n,[7n;9]);(8,[1;7])]
End
Theorem sst_shared_reply:
  let q = [1;2;3;4;5;6;8]; past = [[2;2;4;1;8;5;0;7]]
  in sfe_report [] sfe_example q (q ++ [7]) past = SFWait sst_pair_slots [(4,8,7)] /\
     sfe_report [(4,8,7)] sfe_example q (q ++ [7]) past = SFPaid sst_pair_slots
Proof simp[LET_THM,sfe_report_exact,sfe_example_def,sst_pair_slots_def] >> EVAL_TAC
QED

(* Both the successful and refused proposal name the same two rows. The
   only outstanding premise on the successful one is the recipient's
   replay of its particular transcript. Selecting index 0 in the second
   row proposes 1 where the reached case requires 7. *)
Theorem sst_two_case_picks:
  job.scope = tag /\ job.cases = sst_table /\ job.candidate = 7 ==>
  ((sdp_authorized (sdc_valid verify) (K tag) (K (SOME sst_table))
                   sst_pair_slots (4,8,7) job <=>
    job.selections = [0;1] /\ verify tag sst_table 7 job.selections job.proof_id))
Proof
  simp[sdp_authorized_def,sdp_rows_def,sdp_pick_def,sdp_ids_def,sst_pair_slots_def,
       sst_table_def,sdc_valid_exact,common_decision_def,common_value_def,ALOOKUP_def] >>
  rpt strip_tac >> Cases_on `job.selections` >> simp[valid_picks_def] >>
  Cases_on `t` >> simp[valid_picks_def] >> Cases_on `t'` >> simp[valid_picks_def] >>
  Cases_on `h` >> Cases_on `h'` >> simp[] >> Cases_on `n` >> simp[]
QED
