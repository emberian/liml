Theory holeFuturePairCheckpoint
Ancestors
  holeFutureRecut holeFutureArchiveTransport holeFutureWords framedFuture
  framedFuturePairTransport fieldRegraftArchive replyProtocolService
  replyProtocolWords residentCalculus list pair option arithmetic

(* Persist just the ordered pair of words alongside the original source or
   field frame. This checkpoint survives even a cut where no proof can be
   issued, and contains no obsolete demand or observation to replay. *)
Definition hpc_freeze_def:
  hpc_freeze proof = case hfr_wordpair proof of NONE => NONE
    | SOME (u,v) => SOME (rp_flat [u;v])
End

Definition hpc_resume_def:
  hpc_resume n G vs p slots base ticket =
    case rp_read_rows 2 ticket of SOME ([u;v],[]) => hfr_make n G vs p slots base u v
                                | _ => HFRRejected
End

Theorem hpc_resume_words:
  hpc_resume n G vs p slots base (rp_flat [u;v]) = hfr_make n G vs p slots base u v
Proof
  `rp_read_rows 2 (rp_flat [u;v]) = SOME ([u;v],[])`
    by (mp_tac (Q.SPECL [`[u;v]`,`[]`] rp_read_rows_write) >> simp[]) >>
  simp[hpc_resume_def]
QED

Theorem hpc_recover:
  hpc_freeze proof = SOME ticket ==>
  !base. hpc_resume n G vs p slots base ticket = hfr_check n G vs p slots base proof
Proof
  Cases_on `hfr_wordpair proof` >> simp[hpc_freeze_def] >>
  PairCases_on `x` >> simp[hpc_resume_words,hfr_check_def] >> metis_tac[hpc_resume_words]
QED

Theorem hpc_payload:
  hpc_freeze (hfw_negative u v gift left right) = SOME (rp_flat [u;v]) /\
  LENGTH (rp_flat [u;v]) + 3 <= LENGTH (hfw_negative u v gift left right)
Proof simp[hpc_freeze_def] >> simp[hfw_negative_def,rp_flat_def]
QED

(* One two-row checkpoint gives the exact sequence of outcomes at *any*
   itinerary of independently chosen cuts, including crossings at which the
   old two screens join or funding is temporarily withdrawn. *)
Theorem hpc_run:
  hpc_freeze proof = SOME ticket ==>
  MAP (λbase. hfr_archive base (hfw_archive 0 n G vs p slots proof)) cuts =
  MAP (λbase. hfr_wrap (hfw_archive 0 n G vs p slots)
                       (hpc_resume n G vs p slots base ticket)) cuts
Proof strip_tac >> irule MAP_CONG >> simp[hfr_archive_canonical] >> metis_tac[hpc_recover]
QED

Definition hpc_frame_def:
  hpc_frame n slots ticket a past p flight base =
    case ffr_context base a past p flight of NONE => HFRRejected | SOME (G,env) =>
      ffr_wrap n slots (rp_archive a past p flight)
        (hpc_resume n G env p (MAP RLit past ++ slots) base ticket)
End

Theorem hpc_frame_at:
  ff_read archive = SOME(0,n,slots,proof,a,past,p,flight) /\ hpc_freeze proof = SOME ticket ==>
  ffr_check base archive = hpc_frame n slots ticket a past p flight base
Proof
  strip_tac >> simp[ffr_check_def,ffr_resume_def,hpc_frame_def] >>
  Cases_on `ffr_context base a past p flight` >> simp[] >>
  PairCases_on `x` >> simp[] >> drule hpc_recover >> simp[]
QED

Theorem hpc_frame_run:
  ff_read archive = SOME(0,n,slots,proof,a,past,p,flight) /\ hpc_freeze proof = SOME ticket ==>
  MAP (λbase. ffr_check base archive) cuts = MAP (hpc_frame n slots ticket a past p flight) cuts
Proof strip_tac >> irule MAP_CONG >> simp[] >> metis_tac[hpc_frame_at]
QED
