Theory interactionFieldNative
Ancestors interactionFieldDialogue framedFuture fieldJournalExecution fieldRegraftFlight
          replyProtocolExecution replyProtocolObservation replyProtocolService
          dependentFrameDemand dependentFrame replyProtocolCut list option pair pred_set

(* Keep flight re-admission distinct from a field's own evidence debt. *)
Datatype:
  ifw_offer = IFWFlight ((num # num # num) list) | IFWField rpo_screen
End
Definition ifw_offer_def:
  ifw_inspect G env need p past fs =
    if df_missing fs need = [] then IFWField (ifd_ask G env p past fs)
    else IFWFlight (df_missing fs need)
End
Definition ifw_render_def:
  ifw_render a past p flight r (IFWFlight holes) = 10 :: df_facts_report holes /\
  ifw_render a past p flight r (IFWField screen) = ff_render a past p flight r screen
End

Theorem ifw_machine:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
    fj_machine a p flight fs past extra =
    ifw_render a (past ++ extra) p flight r (ifw_inspect G env need p (past ++ extra) fs)
Proof
  strip_tac >> simp[fj_machine_def,rp_packet_decodes] >>
  drule frg_resume_at_cut >> disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `df_missing fs need = []` >> simp[ifw_offer_def,ifd_ask_def,ifw_render_def,ff_render_exact]
QED

(* The compiled closure is the ordinary vat dispatcher. On success the
   entire ten-word clock/key receipt and exact released archive are visible. *)
Theorem ifw_native:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
  (AppReturns (LIST_TYPE NUM (32::rp_packet fs extra (rp_archive a past p flight)))
     vat_wire_v (LIST_TYPE NUM out) <=>
   out = ifw_render a (past ++ extra) p flight r (ifw_inspect G env need p (past ++ extra) fs))
Proof
  simp[translated_reply_words,GSYM fj_machine_def] >> metis_tac[ifw_machine]
QED

Definition ifw_kind_def[simp]:
  ifw_kind requireInput (RPOField addr) = T /\
  ifw_kind requireInput (RPOResult addr v) = ~requireInput
End
Definition ifw_open_def:
  ifw_open requireInput words <=> case words of [] => F
      | h::t => h = 8n \/ (~requireInput /\ h = 9)
End
Definition ifw_call_def:
  ifw_call requireInput machine fs past extra =
    let words = machine fs past extra in
      if ifw_open requireInput words then SOME words else NONE
End

Triviality ifw_filter_paid:
  FILTER (λf. ~MEM f fs) ds = [] <=> set ds SUBSET set fs
Proof simp[FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

(* A single structurally defined call has a cut-independent byte answer and
   a least support. Looking up an invitation requires tag 8. Submitting a
   value can return either a new invitation or a final value (tags 8/9). *)
Theorem ifw_call_exact:
  frg_flight flight a = SOME (G,env,origin,r,need) ==>
  ifw_call input (fj_machine a p flight) fs past extra =
    case rpo_describe G env p (past ++ extra) of NONE => NONE | SOME (ev,ds) =>
      if ifw_kind input ev /\ set (need ++ ds) SUBSET set fs
      then SOME (ff_render a (past ++ extra) p flight r (RPOOpen ev)) else NONE
Proof
  strip_tac >> rewrite_tac[ifw_call_def,LET_THM] >>
  drule ifw_machine >> disch_then (fn th => rewrite_tac[th]) >>
  rewrite_tac[ifw_offer_def,ifd_ask_def,GSYM rpo_adequate] >>
  Cases_on `rpo_describe G env p (past ++ extra)` >>
  TRY (PairCases_on `x`) >>
  Cases_on `df_missing fs need = []` >>
  fs[df_missing_empty] >> simp[ifw_render_def,rpo_at_def,ifw_open_def,ff_render_def,
      df_facts_report_def,NULL_EQ,ifw_filter_paid] >>
  TRY (Cases_on `x0`) >>
  rw[ifw_open_def,ff_render_def,df_facts_report_def] >> gvs[ff_render_def,df_facts_report_def]
QED

(* The input fiber at a live waiting address can grow while all ticket bytes
   stay identical. The support of the *next head* may still prevent release
   after rp_take accepts the input at its own dependent type. *)
Triviality ifw_wait_words:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs /\
  ifd_ask G env p past fs = RPOOpen (RPOField addr) ==>
  AppReturns (LIST_TYPE NUM (32::rp_packet fs [] (rp_archive a past p flight)))
       vat_wire_v (LIST_TYPE NUM
        (8::(r ++ hfw_address addr ++ rp_archive a past p flight)))
Proof
  strip_tac >> drule ifw_native >> disch_then (fn th => rewrite_tac[th]) >>
  simp[ifw_offer_def,df_missing_empty,ifw_render_def,ff_render_def]
QED

Theorem ifw_input_accepted:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set fs ==>
  (ifd_send G env p past fs x = IFDAccepted xs <=>
    xs = past ++ [x] /\ ?addr.
      ifd_ask G env p past fs = RPOOpen (RPOField addr) /\ rpa_admits fs addr x /\
      AppReturns (LIST_TYPE NUM (32::rp_packet fs [] (rp_archive a past p flight)))
       vat_wire_v (LIST_TYPE NUM
        (8::(r ++ hfw_address addr ++ rp_archive a past p flight))))
Proof
  strip_tac >> simp[ifd_send_open] >> metis_tac[ifw_wait_words]
QED
