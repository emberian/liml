Theory holeDonation
Ancestors holeObservation holeProtocol requestTransport replyProtocolObservation rich_list list combin pair option pred_set

(* Ask which disagreements in an incomplete image could ever become visible
   by adding evidence to this particular cut. Keep only the ordered unpaid
   statements, together with the event they guard. *)
Definition hd_residue_def:
  hd_residue base NONE = NONE /\
  hd_residue base (SOME (event,needs)) =
    SOME (event,FILTER (λf. ~MEM f base) needs)
End

Triviality hd_filter:
  !ds. FILTER (λf. ~MEM f (gift ++ base)) ds =
    FILTER (λf. ~MEM f gift) (FILTER (λf. ~MEM f base) ds)
Proof Induct >> simp[] >> gen_tac >> Cases_on `MEM h gift` >> Cases_on `MEM h base` >> simp[]
QED

Theorem hd_donation:
  !d. rpo_at (gift ++ base) d = rpo_at gift (hd_residue base d)
Proof Cases >> simp[hd_residue_def,rpo_at_def] >> PairCases_on `x` >> simp[hd_residue_def,rpo_at_def,hd_filter]
QED

Theorem hd_future_exact:
  (!gift. rpo_at (gift ++ base) first = rpo_at (gift ++ base) second) <=>
  hd_residue base first = hd_residue base second
Proof rewrite_tac[hd_donation] >> metis_tac[rpo_two_cuts]
QED

Definition hd_outstanding_def:
  hd_outstanding RPOInvalid = [] /\ hd_outstanding (RPOOpen e) = [] /\
  hd_outstanding (RPONeeds ds) = ds
End

Theorem hd_visible_manifest:
  !d. hd_outstanding (rpo_at base d) = rpo_needs (hd_residue base d)
Proof
  Cases >> simp[hd_outstanding_def,hd_residue_def,rpo_at_def] >> PairCases_on `x` >>
  simp[rpo_at_def,hd_residue_def,LET_THM] >> rw[hd_outstanding_def] >> gvs[NULL_EQ]
QED

Triviality hd_unpaid_agree:
  rpo_needs a = rpo_needs b /\ ~(set (rpo_needs a) SUBSET set gift) ==>
  rpo_at gift a = rpo_at gift b
Proof
  Cases_on `a` >> Cases_on `b` >> simp[rpo_at_def] >>
  PairCases_on `x` >> TRY (PairCases_on `x'`) >> simp[rpo_at_def,LET_THM] >>
  rw[] >> gvs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF]
QED

Triviality hd_nub_at:
  !d. rpo_at (nub gift) d = rpo_at gift d
Proof Cases >> simp[rpo_at_def] >> PairCases_on `x` >> simp[rpo_at_def,MEM_nub]
QED

(* When both current screens show the same demand, every field still due
   must be admitted to distinguish the events it hides. Paying exactly that
   visible demand suffices. If the screens already differ, the empty
   donation is the least separator. *)
Definition hd_probe_def:
  hd_probe base first second =
    if rpo_at base first <> rpo_at base second then []
    else nub (hd_outstanding (rpo_at base first))
End

Theorem hd_probe_exact:
  let gift = hd_probe base first second in
    rpo_at (gift ++ base) first <> rpo_at (gift ++ base) second <=>
    hd_residue base first <> hd_residue base second
Proof
  simp[hd_probe_def,LET_THM] >> Cases_on `rpo_at base first = rpo_at base second` >> simp[] >| [
  all_tac, metis_tac[hd_donation,APPEND]] >>
  `rpo_at [] (hd_residue base first) = rpo_at base first /\
   rpo_at [] (hd_residue base second) = rpo_at base second`
    by metis_tac[hd_donation,APPEND] >>
  `rpo_needs (hd_residue base first) = rpo_needs (hd_residue base second)`
    by metis_tac[hd_visible_manifest] >>
  `!d. rpo_at (rpo_needs (hd_residue base first) ++ rpo_needs (hd_residue base second)) d =
        rpo_at (rpo_needs (hd_residue base first)) d`
    by (Cases >> simp[rpo_at_def] >> PairCases_on `x` >> simp[rpo_at_def]) >>
  metis_tac[hd_visible_manifest,hd_donation,hd_nub_at,rpo_two_cuts]
QED

Theorem hd_probe_least:
  rpo_at (gift ++ base) first <> rpo_at (gift ++ base) second ==>
  set (hd_probe base first second) SUBSET set gift
Proof
  simp[hd_probe_def] >> Cases_on `rpo_at base first = rpo_at base second` >> simp[hd_visible_manifest] >>
  metis_tac[hd_donation,hd_unpaid_agree,hd_visible_manifest]
QED

Triviality hd_uniform:
  !possible view. (?value. hpo_forces possible view value) <=>
    (?w. possible w) /\ !w z. possible w /\ possible z ==> view w = view z
Proof simp[hpo_forces_def] >> metis_tac[]
QED

(* A single call of the hole classifier on the residue channel decides
   uniformity for all future donations. Different gifts can yield different
   uniform results. Each gift is identical across the compared completions. *)
Theorem hd_all_donations:
  !possible packed.
  (?value. hpo_forces possible (hd_residue base o packed) value) <=>
    !gift. ?screen. hpo_forces possible (rpo_at (gift ++ base) o packed) screen
Proof simp[hd_uniform] >> metis_tac[hd_future_exact]
QED

Definition hd_channel_def:
  hd_channel base (w:num list) d = hd_residue base d
End

Theorem hd_resident_all_donations:
  (?value. hpo_forces possible (hpo_observe (hd_channel base) t) value) <=>
  !gift. ?screen. hpo_forces possible (hpo_observe (hpo_admitted (gift ++ base)) t) screen
Proof
  simp[hd_uniform,hpo_observe_def,hpo_admitted_def,hd_channel_def] >> metis_tac[hd_future_exact]
QED

Theorem hd_resident_stable_hit:
  hpo_forces possible (hpo_observe (hd_channel base) t) value ==>
  !gift. hpo_forces possible (hpo_observe (hpo_admitted (gift ++ base)) t) (rpo_at gift value)
Proof simp[hpo_forces_def,hpo_observe_def,hpo_admitted_def,hd_channel_def,hd_donation] >> metis_tac[]
QED

Theorem hd_resident_probe:
  hpo_split possible (hpo_observe (hd_channel base) t) w z ==>
  let gift = hd_probe base (hp_pack (hp_run (rq_env w) t)) (hp_pack (hp_run (rq_env z) t)) in
  hpo_split possible (hpo_observe (hpo_admitted (gift ++ base)) t) w z
Proof
  simp[hpo_split_def,hpo_observe_def,hpo_admitted_def,hd_channel_def,LET_THM] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] hd_probe_exact]
QED

(* The same pair of fillings must be compared at one recipient. Every
   donation that makes those two screens differ contains this certificate's
   proposed gift, independently of the order of facts at the recipient. *)
Theorem hd_resident_least:
  hpo_split possible (hpo_observe (hd_channel base) t) w z ==>
  let gift = hd_probe base (hp_pack (hp_run (rq_env w) t)) (hp_pack (hp_run (rq_env z) t)) in
  !other. hpo_split possible (hpo_observe (hpo_admitted (other ++ base)) t) w z ==>
          set gift SUBSET set other
Proof
  simp[hpo_split_def,hpo_observe_def,hpo_admitted_def,hd_channel_def,LET_THM] >>
  metis_tac[hd_probe_least]
QED
