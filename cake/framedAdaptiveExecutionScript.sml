Theory framedAdaptiveExecution
Ancestors framedAdaptiveCuts framedAdaptive replyAdaptiveCuts replyAdaptive
          replyProtocolService replyProtocolExecution fieldRegraftExecution
          fieldRegraftService fieldRegraftWords fieldRegraftFusion fieldRegraftArchive
          fieldRegraftFlight framedFutureObservation requestMoveExecution vatTranslation vatWire
          holeDonation replyProtocolObservation list pred_set

(* The CakeML closure has a unique list-valued return for every field
   packet. Observe the typed head relative to the supplied receipt. *)
Definition fac_machine_view_def:
  fac_machine_view r a past p flight (xs,fs) =
    THE (ff_observe r (@out. AppReturns
        (LIST_TYPE NUM (32 :: rp_packet fs xs (rp_archive a past p flight)))
        vat_wire_v (LIST_TYPE NUM out)))
End

Theorem fac_machine_exact:
  fac_machine_view r a past p flight = ffa_wire_view r a past p flight
Proof
  simp[FUN_EQ_THM,pairTheory.FORALL_PROD,fac_machine_view_def,ffa_wire_view_def,translated_reply_words]
QED

(* Both the antecedent and every subsequent screen use the same deployed
   worker closure. Donations may be chosen adaptively at each new screen. *)
Theorem translated_fac_regraft:
  frg_issued f /\ frg_issued h /\
  AppReturns (LIST_TYPE NUM (36 :: frg_packet fs gs transport a xs p f b q h))
    vat_wire_v (LIST_TYPE NUM (frg_success ys (8::payload))) ==>
  ?G env H ws anch r s need more.
    frf_funded fs f a p xs G env anch r need /\
    frf_funded gs h b q ys H ws anch s more /\
    ((!plan. rpa_play (fac_machine_view r a xs p f) ([],fs) [] plan =
             rpa_play (fac_machine_view s b ys q h) ([],gs) [] plan) <=>
      hd_residue fs (rpo_describe G env p xs) =
      hd_residue gs (rpo_describe H ws q ys) /\
      !gift addr x. rpa_pin G env p xs ([],gift ++ fs) = RPOOpen (RPOField addr) ==>
        (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x) /\
        (rpa_admits (gift ++ fs) addr x ==>
          rac_same (rpa_pin G env p xs) ([x],gift ++ fs) (rpa_pin H ws q ys) ([x],gift ++ gs)))
Proof
  strip_tac >> gvs[translated_frg_packet] >>
  rewrite_tac[fac_machine_exact,GSYM rac_adaptive_exact] >> irule fac_regraft_observation >> metis_tac[]
QED
