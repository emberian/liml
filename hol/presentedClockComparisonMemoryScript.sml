Theory presentedClockComparisonMemory
Ancestors presentedClockStreamClients presentedClockStreamGuards presentedClockStreaming
          presentedClockObservationSquares presentedClockObservation
          alist option list pair

(* A roster names its own quotient. Reading the first representative makes
   canonicalization executable even when the occurrence type has no order. *)
Definition pcsk_same_def:
  pcsk_same xs ns old read x y = pcsb_memory xs ns old [(x,y)] read
End
Definition pcsk_rep_def:
  pcsk_rep xs ns old read x =
    case FIND (pcsk_same xs ns old read x) xs of NONE => x | SOME y => y
End

Theorem pcsk_same_exact:
  pcr_chart xs ns old /\ MEM x xs /\ MEM y xs ==>
  (pcsk_same xs ns old read x y <=> pcsb_indist ns old read x y)
Proof simp[pcsk_same_def,pcsb_memory_exact]
QED

Triviality pcsk_equiv:
  pcsb_indist ns old read x x /\
  (pcsb_indist ns old read x y ==> pcsb_indist ns old read y x) /\
  (pcsb_indist ns old read x y /\ pcsb_indist ns old read y z ==>
   pcsb_indist ns old read x z)
Proof simp[pcsb_indist_def] >> metis_tac[]
QED

Triviality pcsk_find_cong:
  !xs. (!z. MEM z xs ==> (p z <=> q z)) ==> FIND p xs = FIND q xs
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Triviality pcsk_find_none:
  !xs. FIND p xs = NONE <=> !x. MEM x xs ==> ~p x
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Triviality pcsk_find_some:
  !xs z. FIND p xs = SOME z ==> MEM z xs /\ p z
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem pcsk_paid_rep:
  pcr_chart xs ns old /\ MEM x xs ==>
  MEM (pcsk_rep xs ns old read x) xs /\
  pcsb_indist ns old read x (pcsk_rep xs ns old read x)
Proof
  strip_tac >> simp[pcsk_rep_def] >>
  Cases_on `FIND (pcsk_same xs ns old read x) xs` >>
  gvs[pcsk_find_none] >> metis_tac[pcsk_find_some,pcsk_same_exact,pcsk_equiv]
QED

Theorem pcsk_rep_exact:
  pcr_chart xs ns old /\ MEM x xs /\ MEM y xs ==>
  (pcsk_rep xs ns old read x = pcsk_rep xs ns old read y <=> pcsb_indist ns old read x y)
Proof
  strip_tac >> eq_tac >- metis_tac[pcsk_paid_rep,pcsk_equiv] >>
  strip_tac >>
  `FIND (pcsk_same xs ns old read x) xs = FIND (pcsk_same xs ns old read y) xs`
    by (irule pcsk_find_cong >> metis_tac[pcsk_equiv,pcsk_same_exact]) >>
  Cases_on `FIND (pcsk_same xs ns old read y) xs` >>
  gvs[pcsk_rep_def,pcsk_find_none] >> metis_tac[pcsk_same_exact,pcsk_equiv]
QED

Theorem pcsk_action_cong:
  pco_legal ns u /\ pcsb_indist ns old read x y ==>
  pcsb_indist ns old read (pcr_eval old u x) (pcr_eval old u y)
Proof
  rw[pcsb_indist_def] >>
  qpat_x_assum `!w. _` (qspec_then `u ++ w` mp_tac) >>
  fs[pco_legal_def,pcr_eval_def,pco_word_append]
QED

Theorem pcsk_readback:
  pcr_chart xs ns old /\ MEM x xs ==>
  read (pcsk_rep xs ns old read x) = read x
Proof
  strip_tac >> `pcsb_indist ns old read x (pcsk_rep xs ns old read x)` by metis_tac[pcsk_paid_rep] >>
  fs[pcsb_indist_def] >>
  qpat_x_assum `!w. _` (qspec_then `[]` mp_tac) >> simp[pco_legal_def,pcr_eval_def,pco_word_def]
QED

Theorem pcsk_rep_update:
  pcr_chart xs ns old /\ MEM x xs /\ pco_legal ns u ==>
  pcsk_rep xs ns old read (pcr_eval old u (pcsk_rep xs ns old read x)) =
  pcsk_rep xs ns old read (pcr_eval old u x)
Proof
  strip_tac >>
  `MEM (pcsk_rep xs ns old read x) xs /\ pcsb_indist ns old read x (pcsk_rep xs ns old read x)`
     by metis_tac[pcsk_paid_rep] >>
  `MEM (pcr_eval old u (pcsk_rep xs ns old read x)) xs /\ MEM (pcr_eval old u x) xs`
     by metis_tac[pcr_members] >>
  simp[pcsk_rep_exact] >> irule pcsk_action_cong >> metis_tac[pcsk_equiv]
QED

(* Even an exact archive can be partial at a new receiving cut. A row
   lookup carries that absence through the update. Each saved name retains
   only the source distinctions open to the registered reader. *)
Definition pcsk_snapshot_def:
  pcsk_snapshot xs ns old read ys f =
    MAP (λy. (y,SOME (pcsk_rep xs ns old read (f y)))) ys
End
Definition pcsk_lookup_def:
  pcsk_lookup table y = OPTION_JOIN (ALOOKUP table y)
End
Definition pcsk_step_def:
  pcsk_step xs ns old read ys fresh u v table =
    MAP (λy. (y,OPTION_MAP (λa. pcsk_rep xs ns old read (pcr_eval old u a))
                  (pcsk_lookup table (pcr_eval fresh (pcs_inverse v) y)))) ys
End

Theorem pcsk_snapshot_exact:
  pcr_chart xs ns old /\ (!y. MEM y ys ==> MEM (f y) xs /\ MEM (h y) xs) ==>
  (pcsk_snapshot xs ns old read ys f = pcsk_snapshot xs ns old read ys h <=>
   psc_guard xs ns old ys f h read)
Proof simp[pcsk_snapshot_def,MAP_EQ_f,psc_guard_exact,pcsk_rep_exact] >> metis_tac[pcsk_rep_exact]
QED

Theorem pcsk_lookup_snapshot:
  !ys y. pcsk_lookup (pcsk_snapshot xs ns old read ys f) y =
    if MEM y ys then SOME (pcsk_rep xs ns old read (f y)) else NONE
Proof
  Induct >> simp[pcsk_lookup_def,pcsk_snapshot_def,ALOOKUP_def] >> rw[] >>
  fs[pcsk_lookup_def,pcsk_snapshot_def]
QED

Theorem pcsk_step_snapshot:
  pcr_chart xs ns old /\ pcr_chart ys ms fresh /\ pco_legal ns u /\ pco_legal ms v /\
  (!y. MEM y ys ==> MEM (f y) xs) ==>
  pcsk_step xs ns old read ys fresh u v (pcsk_snapshot xs ns old read ys f) =
  pcsk_snapshot xs ns old read ys (pcr_carry old fresh f u v)
Proof
  rpt strip_tac >> simp[pcsk_step_def,pcsk_snapshot_def,MAP_EQ_f] >> rpt strip_tac >>
  `MEM (pcr_eval fresh (pcs_inverse v) y) ys` by metis_tac[pcr_members,pcs_inverse_legal] >>
  simp[GSYM pcsk_snapshot_def,pcsk_lookup_snapshot,pcr_carry_def,pcsk_rep_update]
QED
