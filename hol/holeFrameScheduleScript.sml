Theory holeFrameSchedule
Ancestors holeFrame holeFrameExample option pair list

(* An admitted projection is a resident command payload. Its scheduled
   consumer keeps the receipts already obtained and suspends at the first
   unavailable projection. The suffix retains its original program order. *)
Definition hfs_run_def:
  hfs_run release [] = ([],[]) /\
  hfs_run release (v::vs) =
    case release v of
      NONE => ([],v::vs)
    | SOME receipt => let (done,rest) = hfs_run release vs in ((v,receipt)::done,rest)
End

Theorem hfs_order:
  !vs. MAP FST (FST (hfs_run release vs)) ++ SND (hfs_run release vs) = vs
Proof
  Induct >> simp[hfs_run_def] >> gen_tac >> Cases_on `release h` >> simp[] >>
  Cases_on `hfs_run release vs` >> fs[]
QED

Theorem hfs_admission:
  !vs. EVERY (λ(v,receipt). release v = SOME receipt) (FST (hfs_run release vs)) /\
       (SND (hfs_run release vs) = [] \/ release (HD (SND (hfs_run release vs))) = NONE)
Proof
  Induct >> simp[hfs_run_def] >> gen_tac >> Cases_on `release h` >> simp[] >>
  Cases_on `hfs_run release vs` >> fs[]
QED

Theorem hfs_append:
  !vs ws. hfs_run release (vs ++ ws) =
    let (done,rest) = hfs_run release vs in
      if rest = [] then (done ++ FST (hfs_run release ws), SND (hfs_run release ws))
      else (done,rest ++ ws)
Proof
  Induct >> simp[hfs_run_def] >> rpt gen_tac >> Cases_on `release h` >> simp[] >>
  Cases_on `hfs_run release vs` >> simp[] >> rw[]
QED

Definition hfs_release_def:
  hfs_release n tape fs q warrant reply v =
    hf_release (hf_snapshot n tape fs q v warrant reply)
End

(* Numerical vacancies in the unrelated ticket do not affect either the
   released bytes or the receiving cut's outstanding evidence. *)
Theorem hfs_incoming_ignores_warrant:
  hf_snapshot n tape fs q HFIncoming warrant reply = hf_snapshot n tape fs q HFIncoming NONE reply
Proof
  Cases_on `hf_open n tape q` >> simp[hf_snapshot_def,hf_words_def,hf_gaps_def,
    hf_receives_def,hf_dispatches_def,hf_known_facts_def,LET_THM]
QED

Theorem hfs_dispatch_ignores_reply:
  hf_snapshot n tape fs q HFDispatch warrant reply = hf_snapshot n tape fs q HFDispatch warrant NONE
Proof
  Cases_on `hf_open n tape q` >> simp[hf_snapshot_def,hf_words_def,hf_gaps_def,
    hf_receives_def,hf_dispatches_def,hf_known_facts_def,LET_THM]
QED

(* Recipient holds the exact double-swap callback of the frame example.
   The incoming ticket has already arrived. The cut admits a warrant for
   20 only. Its value is still a hole in this screenshot. *)
Definition hfs_trace_def:
  hfs_trace w = FST (hfs_run (hfs_release 1 [1] [(2,7,31);(0,7,20)] hf_saved
                              (SOME w) (SOME 31)) [HFIncoming; HFDispatch])
End

Theorem hfs_first:
  !w. ?tail. hfs_trace w = (HFIncoming,[31;31]) :: tail
Proof
  gen_tac >>
  `hfs_release 1 [1] [(2,7,31);(0,7,20)] hf_saved (SOME w) (SOME 31) HFIncoming =
     SOME [31;31]` by
    (simp[hfs_release_def,Once hfs_incoming_ignores_warrant] >> EVAL_TAC) >>
  simp[hfs_trace_def,hfs_run_def] >>
  Cases_on `hfs_release 1 [1] [(2,7,31);(0,7,20)] hf_saved (SOME w) (SOME 31) HFDispatch` >>
  simp[]
QED

Theorem hfs_blocked_saved:
  hfs_run (hfs_release 1 [1] [(2,7,31);(0,7,20)] hf_saved NONE (SOME 31)) [HFIncoming;HFDispatch] =
    ([(HFIncoming,[31;31])],[HFDispatch]) /\
  hfs_trace 20 = [(HFIncoming,[31;31]);(HFDispatch,[7;0;0;7;20;20])] /\
  hfs_trace 21 = [(HFIncoming,[31;31])]
Proof EVAL_TAC
QED
