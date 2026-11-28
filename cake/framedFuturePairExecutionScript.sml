Theory framedFuturePairExecution
Ancestors framedFuturePairTransport framedFutureExecution holeFutureRecut
  framedFutureObservation framedFuture fieldRegraftFlight replyProtocolService
  holeFutureCertificate holeFutureWords requestMoveExecution vatTranslation
  list option pred_set

Theorem translated_ffr_verified =
  REWRITE_RULE [GSYM translated_ff_words] ffr_verified

Theorem translated_ffr_unfunded =
  REWRITE_RULE [GSYM translated_ff_words] ffr_unfunded

Triviality ffr_option_ext:
  (x = y) <=> !s. (x = SOME s <=> y = SOME s)
Proof Cases_on `x` >> Cases_on `y` >> simp[] >> eq_tac >> rw[] >> pop_assum (qspec_then `x` mp_tac) >> simp[]
QED

(* Equality of the two ordinary receiving closures' observable heads. An
   open field may carry different private residual bytes at the two inputs. *)
Theorem translated_ffr_join:
  ff_read archive = SOME (0,n,slots,old,a,past,p,flight) /\
  frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
  frg_path env p past = SOME (T,branchFacts) /\ hfr_wordpair old = SOME (u,v) ==>
  (ffr_check base archive = HFRJoined <=>
    hfc_enter n G env p (MAP RLit past ++ slots) base /\ LENGTH u = n /\ LENGTH v = n /\
    !gift head.
      (ff_machine_head r base gift slots u (rp_archive a past p flight) head <=>
       ff_machine_head r base gift slots v (rp_archive a past p flight) head))
Proof
  strip_tac >> drule_all ffr_join_exact >>
  simp[ff_machine_head_exact] >> metis_tac[ffr_option_ext]
QED
