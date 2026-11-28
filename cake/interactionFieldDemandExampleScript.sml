Theory interactionFieldDemandExample
Ancestors interactionFieldDialogue interactionFieldNative fieldJournalExecution fieldJournal
          replyAdaptive framedFuture fieldRegraftFlight
          replyProtocolExecution replyProtocolService replyProtocolObservation replyProtocolCut
          replyProtocol residentCalculus holeFutureWords dependentFrame list pred_set

(* The input is always a natural. The continuation quotes a ground witness
   from the environment, whose membership must be checked at the current cut. *)
Definition ifx_program_def:
  ifx_program root key value =
    RPRead RNat (RPReturn (RGround (RLit root) (RLit key)) (RKnown root key value))
End

Theorem ifx_typed:
  rp_check_code G (ifx_program root key value)
Proof
  EVAL_TAC
QED

Theorem ifx_initial:
  rpo_describe G env (ifx_program root key value) [] = SOME (RPOField NONE,[])
Proof
  simp[rpo_describe_def,ifx_typed,ifx_program_def,rp_walk_def,rp_peek_def] >> EVAL_TAC
QED

Theorem ifx_after_input:
  rpo_describe G env (ifx_program root key value) [x] =
    SOME (RPOResult (SOME (root,key)) value,[(root,key,value)])
Proof
  simp[rpo_describe_def,ifx_typed,ifx_program_def,rp_walk_def,rp_step_def,rp_peek_def] >>
  EVAL_TAC
QED

Theorem ifx_source_accepts:
  ifd_send G env (ifx_program root key value) [] fs x = IFDAccepted [x]
Proof
  simp[ifd_send_open,ifd_ask_def,GSYM rpo_adequate,ifx_initial,rpo_at_def]
QED

Theorem ifx_native_exact:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\ set need SUBSET set fs ==>
  (AppReturns (LIST_TYPE NUM (32::rp_packet fs [x] (rp_archive a [] (ifx_program root key value) flight)))
    vat_wire_v (LIST_TYPE NUM out) <=>
   out = if MEM (root,key,value) fs then 9::(receipt ++ [1;root;key;value])
         else [6;1;root;key;value])
Proof
  strip_tac >> pure_rewrite_tac[translated_reply_fields] >>
  drule_all frg_resume_funded >> disch_then (fn th => rewrite_tac[th]) >>
  simp[ff_render_exact,GSYM rpo_adequate,ifx_after_input,rpo_at_def] >>
  Cases_on `MEM (root,key,value) fs` >>
  simp[ff_render_def,hfw_address_def,df_facts_report_def] >> metis_tac[]
QED

(* The old cut really receives tag 6 on the physical send. The exact same
   pinned continuation and reply return tag 9 precisely when the donation
   contains the missing fact. Any transferred receipt is preserved verbatim. *)
Theorem ifx_least_repair:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\ set need SUBSET set fs /\
  ~MEM (root,key,value) fs ==>
  let p = ifx_program root key value;
      arch = rp_archive a [] p flight in
  ifd_send G env p [] fs x = IFDAccepted [x] /\
  AppReturns (LIST_TYPE NUM (32::rp_packet fs [x] arch)) vat_wire_v
             (LIST_TYPE NUM [6;1;root;key;value]) /\
  !gift. (AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ fs) [x] arch)) vat_wire_v
                     (LIST_TYPE NUM (9::(receipt ++ [1;root;key;value]))) <=>
          MEM (root,key,value) gift)
Proof
  strip_tac >> simp[ifx_source_accepts] >> conj_tac
  >- (drule_all ifx_native_exact >> simp[]) >>
  gen_tac >> `set need SUBSET set (gift ++ fs)` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  drule_all (Q.INST [`fs` |-> `gift ++ fs`] ifx_native_exact) >>
  disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `MEM (root,key,value) gift` >> simp[]
QED

(* On an arbitrary replacement cut the flight and the returned witness have
   jointly least support. Revoking the flight takes priority over field debt. *)
Theorem ifx_release_support:
  frg_flight flight a = SOME (G,env,origin,receipt,need) ==>
  (AppReturns (LIST_TYPE NUM
       (32::rp_packet fs [x] (rp_archive a [] (ifx_program root key value) flight)))
     vat_wire_v (LIST_TYPE NUM (9::(receipt ++ [1;root;key;value]))) <=>
   set ((root,key,value)::need) SUBSET set fs)
Proof
  strip_tac >> Cases_on `set need SUBSET set fs`
  >- (drule_all ifx_native_exact >> disch_then (fn th => rewrite_tac[th]) >>
      Cases_on `MEM (root,key,value) fs` >> simp[]) >>
  pure_rewrite_tac[translated_reply_fields] >>
  drule frg_resume_at_cut >> disch_then (fn th => rewrite_tac[th]) >>
  simp[dependentFrameDemandTheory.df_missing_empty]
QED

(* Reopening the question and submitting its answer use different cuts of
   the same evidence. The actual wrapper needs only the pinned flight to
   offer the natural; releasing the return also needs its ground witness. *)
Theorem ifx_wrapper:
  frg_flight flight a = SOME (G,env,origin,receipt,need) ==>
  let p = ifx_program root key value; machine = fj_machine a p flight in
    ifw_call T machine fs [] [] =
      (if set need SUBSET set fs then SOME (8::(receipt ++ [0] ++ rp_archive a [] p flight))
       else NONE) /\
    ifw_call F machine fs [] [x] =
      (if set ((root,key,value)::need) SUBSET set fs then SOME (9::(receipt ++ [1;root;key;value]))
       else NONE)
Proof
  strip_tac >> drule ifw_call_exact >> disch_then (fn th => simp[th,ifx_initial,ifx_after_input,
    ff_render_def,hfw_address_def,CONJ_COMM,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"])
QED

Triviality ifx_machine_words:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\ set need SUBSET set fs ==>
  fj_machine a (ifx_program root key value) flight fs [] [x] =
    if MEM (root,key,value) fs then 9::(receipt ++ [1;root;key;value])
    else [6;1;root;key;value]
Proof
  strip_tac >> pure_rewrite_tac[fj_machine_def,GSYM translated_reply_words] >>
  drule_all ifx_native_exact >> disch_then (fn th => rewrite_tac[th])
QED

(* The journal keeps the old cursor at an unpaid return. Retrying the same
   resolved intent at a funded cut commits the answer, stamp and receipt. *)
Theorem ifx_journal:
  frg_flight flight a = SOME (G,env,origin,receipt,need) /\ set need SUBSET set fs /\
  resolve intent = SOME x ==>
  let machine = fj_machine a (ifx_program root key value) flight;
      initial = FJState [] NONE entries;
      words = 9::(receipt ++ [1;root;key;value]) in
  fj_supply machine resolve stamp fs 0 intent initial =
    if MEM (root,key,value) fs then
      (FJState [x] (SOME (stamp,words)) ((0,intent,stamp,words)::entries),
       FJAccepted stamp words)
    else (initial,FJRefused [6;1;root;key;value])
Proof
  strip_tac >> drule_all ifx_machine_words >> disch_then (fn th => simp[fj_supply_def,th]) >>
  Cases_on `MEM (root,key,value) fs` >> simp[fj_success_def]
QED
