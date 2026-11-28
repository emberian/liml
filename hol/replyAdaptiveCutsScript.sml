Theory replyAdaptiveCuts
Ancestors replyAdaptive replyProtocolObservation holeDonation list pred_set

(* Two custodians may observe the same question while admitting different
   answers. Play each policy against its own cut; donations are shared. *)
Definition rac_same_def:
  rac_same v l w r <=> !ms. rpa_trace v l ms = rpa_trace w r ms
End

Definition rac_step_def[simp]:
  rac_step R NONE NONE = T /\
  rac_step R NONE (SOME r) = F /\
  rac_step R (SOME l) NONE = F /\
  rac_step R (SOME l) (SOME r) = R l r
End

Triviality rac_trace_nonempty[simp]:
  rpa_trace v st ms <> []
Proof Cases_on `ms` >> simp[rpa_trace_def]
QED

Theorem rac_unfold:
  rac_same v l w r <=>
    v l = w r /\ !m. rac_step (\a b. rac_same v a w b)
                             (rpa_next l (v l) m) (rpa_next r (w r) m)
Proof
  eq_tac >> strip_tac
  >- (conj_tac
      >- (fs[rac_same_def] >> first_x_assum (qspec_then `[]` mp_tac) >> simp[rpa_trace_def]) >>
      gen_tac >> fs[rac_same_def] >>
      Cases_on `rpa_next l (v l) m` >> Cases_on `rpa_next r (w r) m` >>
      simp[] >> TRY (first_x_assum (qspec_then `[m]` mp_tac) >> simp[rpa_trace_def] >> NO_TAC) >>
      gen_tac >> first_x_assum (qspec_then `m::ms` mp_tac) >> simp[rpa_trace_def]) >>
  rw[rac_same_def] >> Cases_on `ms` >> simp[rpa_trace_def] >>
  first_x_assum (qspec_then `h` mp_tac) >>
  Cases_on `rpa_next l (w r) h` >> Cases_on `rpa_next r (w r) h` >> simp[rac_same_def]
QED

Theorem rac_strategies:
  !plan l r hist. rac_same v l w r ==>
      rpa_play v l hist plan = rpa_play w r hist plan
Proof
  Induct >> simp[rpa_play_def] >> rpt strip_tac >>
  drule (iffLR rac_unfold) >> strip_tac >> simp[LET_THM] >>
  first_x_assum (qspec_then `h (w r::hist)` mp_tac) >>
  Cases_on `rpa_next l (w r) (h (w r::hist))` >>
  Cases_on `rpa_next r (w r) (h (w r::hist))` >> simp[] >> metis_tac[]
QED

Triviality rac_script:
  !ms st hist. rpa_play v st hist (MAP K ms) = rpa_trace v st ms
Proof
  Induct >> simp[rpa_play_def,rpa_trace_def,LET_THM] >>
  rpt gen_tac >> Cases_on `rpa_next st (v st) h` >> simp[]
QED

Theorem rac_adaptive_exact:
  rac_same v l w r <=> !plan. rpa_play v l [] plan = rpa_play w r [] plan
Proof eq_tac >- metis_tac[rac_strategies] >> metis_tac[rac_script,rac_same_def]
QED

Theorem rac_coinduction:
  (!l r. R l r ==> v l = w r /\
     !m. rac_step R (rpa_next l (v l) m) (rpa_next r (w r) m)) ==>
  !l r. R l r ==> rac_same v l w r
Proof
  strip_tac >>
  `!ms l r. R l r ==> rpa_trace v l ms = rpa_trace w r ms` suffices_by metis_tac[rac_same_def] >>
  Induct >> rpt strip_tac >> res_tac >> simp[rpa_trace_def] >>
  first_x_assum (qspec_then `h` mp_tac) >>
  Cases_on `rpa_next l (w r) h` >> Cases_on `rpa_next r (w r) h` >> simp[] >> metis_tac[]
QED

Theorem rac_shared_gift:
  rac_same v (xs,fs) w (ys,gs) ==> rac_same v (xs,gift ++ fs) w (ys,gift ++ gs)
Proof
  rw[Once rac_unfold] >>
  first_x_assum (qspec_then `RPADonate gift` mp_tac) >> simp[rpa_next_def]
QED

Definition rac_round_def:
  rac_round v xs fs w ys gs <=>
    !gift. v (xs,gift ++ fs) = w (ys,gift ++ gs) /\
      !addr x. v (xs,gift ++ fs) = RPOOpen (RPOField addr) ==>
        (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x) /\
        (rpa_admits (gift ++ fs) addr x ==>
          rac_same v (xs ++ [x],gift ++ fs) w (ys ++ [x],gift ++ gs))
End

Triviality rac_round_gift:
  rac_round v xs fs w ys gs ==> rac_round v xs (gift ++ fs) w ys (gift ++ gs)
Proof simp[rac_round_def] >> metis_tac[APPEND_ASSOC]
QED

Triviality rac_round_send:
  rac_round v xs fs w ys gs ==>
    v (xs,fs) = w (ys,gs) /\
    !x. rac_step (\a b. rac_same v a w b)
      (rpa_next (xs,fs) (v (xs,fs)) (RPASend x)) (rpa_next (ys,gs) (w (ys,gs)) (RPASend x))
Proof
  simp[rac_round_def] >> strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >> simp[] >>
  strip_tac >> simp[rpa_next_def] >> Cases_on `w (ys,gs)` >> simp[] >>
  Cases_on `r` >> gvs[] >> gen_tac >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem rac_round_exact:
  rac_same v (xs,fs) w (ys,gs) <=> rac_round v xs fs w ys gs
Proof
  eq_tac >> strip_tac
  >- (simp[rac_round_def] >> gen_tac >>
      `rac_same v (xs,gift ++ fs) w (ys,gift ++ gs)` by metis_tac[rac_shared_gift] >>
      drule (iffLR rac_unfold) >> strip_tac >> simp[] >> rpt strip_tac >>
      qpat_x_assum `!m. _` (qspec_then `RPASend x` mp_tac) >>
      gvs[rpa_next_def] >> rw[] >> gvs[]) >>
  simp[rac_same_def] >>
  `!ms xs fs ys gs. rac_round v xs fs w ys gs ==> rpa_trace v (xs,fs) ms = rpa_trace w (ys,gs) ms` suffices_by metis_tac[] >>
  Induct >> rpt strip_tac >> drule rac_round_send >> strip_tac >> simp[rpa_trace_def] >>
  Cases_on `h` >- (simp[rpa_next_def] >> metis_tac[rac_round_gift]) >>
  first_x_assum (qspec_then `n` mp_tac) >>
  BasicProvers.every_case_tac >> gvs[rac_same_def]
QED

Theorem rac_two_residues:
  (!gift. rpo_at (gift ++ fs) d = rpo_at (gift ++ gs) e) <=>
    hd_residue fs d = hd_residue gs e
Proof rewrite_tac[hd_donation] >> metis_tac[rpo_two_cuts]
QED

Theorem rac_pinned_bisimulation:
  let v = rpa_pin G env p past; w = rpa_pin H ws q other in
  rac_same v (xs,fs) w (ys,gs) <=>
    hd_residue fs (rpo_describe G env p (past ++ xs)) =
    hd_residue gs (rpo_describe H ws q (other ++ ys)) /\
    !gift addr x. v (xs,gift ++ fs) = RPOOpen (RPOField addr) ==>
      (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x) /\
      (rpa_admits (gift ++ fs) addr x ==>
        rac_same v (xs ++ [x],gift ++ fs) w (ys ++ [x],gift ++ gs))
Proof
  simp[LET_THM] >> rewrite_tac[Once rac_round_exact] >>
  simp[rac_round_def,rpa_pin_def,GSYM rac_two_residues] >> metis_tac[]
QED

Triviality rac_member_ext:
  set fs = set gs ==> rpa_admits fs addr x = rpa_admits gs addr x
Proof
  Cases_on `addr` >> simp[] >> PairCases_on `x'` >> simp[EXTENSION]
QED

Theorem rac_at_ext:
  set fs = set gs ==> rpo_at fs d = rpo_at gs d
Proof
  strip_tac >>
  `(λf. ~MEM f fs) = (λf. ~MEM f gs)` by (simp[FUN_EQ_THM] >> fs[EXTENSION]) >>
  Cases_on `d` >> simp[rpo_at_def] >> PairCases_on `x` >> simp[rpo_at_def]
QED

Theorem rac_same_cut_set:
  set fs = set gs ==>
  rac_same (rpa_pin G env p past) (xs,fs) (rpa_pin G env p past) (xs,gs)
Proof
  strip_tac >>
  irule (BETA_RULE (Q.INST
    [`R` |-> `λl r. FST l = FST r /\ set (SND l) = set (SND r)`] rac_coinduction)) >>
  simp[] >> rpt gen_tac >> PairCases_on `l` >> PairCases_on `r` >> simp[] >> strip_tac >> gvs[] >>
  `rpa_pin G env p past (l0,l1) = rpa_pin G env p past (l0,r1)`
    by (simp[rpa_pin_def] >> metis_tac[rac_at_ext]) >>
  simp[] >> Cases >> simp[rpa_next_def] >> Cases_on `rpa_pin G env p past (l0,r1)` >> simp[] >>
  Cases_on `r` >> simp[] >>
  `rpa_admits l1 o' n = rpa_admits r1 o' n` by metis_tac[rac_member_ext] >>
  rw[] >> simp[]
QED

(* Before a guarded field is visible, the shared donor must already pay
   its exposed debt. At that least payment, compare the whole input domain
   once. Subsequent common gifts preserve agreement of those domains. *)
Theorem rac_minimum_domain:
  (!gift x. set ds SUBSET set gift ==>
     (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x)) <=>
  (!x. rpa_admits (ds ++ fs) addr x <=> rpa_admits (ds ++ gs) addr x)
Proof
  Cases_on `addr` >> simp[] >> PairCases_on `x` >>
  simp[SUBSET_DEF,MEM_APPEND] >> metis_tac[]
QED

Theorem rac_ground_domain_difference:
  (rpa_admits (ds ++ fs) (SOME (root,key)) x <>
   rpa_admits (ds ++ gs) (SOME (root,key)) x) <=>
  ~MEM (root,key,x) ds /\ (MEM (root,key,x) fs <> MEM (root,key,x) gs)
Proof simp[MEM_APPEND] >> metis_tac[]
QED

Triviality rac_exposes:
  hd_residue fs d = SOME (RPOField addr,ds) ==>
  (rpo_at (gift ++ fs) d = RPOOpen (RPOField a) <=> set ds SUBSET set gift /\ a = addr)
Proof
  simp[hd_donation] >> strip_tac >> simp[rpo_at_def,LET_THM] >>
  rw[] >> gvs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Theorem rac_field_comparison:
  let v = rpa_pin G env p past; w = rpa_pin H ws q other in
  hd_residue fs (rpo_describe G env p (past ++ xs)) = SOME (RPOField addr,ds) /\
  hd_residue gs (rpo_describe H ws q (other ++ ys)) = SOME (RPOField addr,ds) ==>
  (rac_same v (xs,fs) w (ys,gs) <=>
    (!x. rpa_admits (ds ++ fs) addr x <=> rpa_admits (ds ++ gs) addr x) /\
    !gift x. set ds SUBSET set gift /\ rpa_admits (gift ++ fs) addr x ==>
      rac_same v (xs ++ [x],gift ++ fs) w (ys ++ [x],gift ++ gs))
Proof
  simp[LET_THM] >> strip_tac >>
  rewrite_tac[Once (SIMP_RULE (srw_ss()) [LET_THM] rac_pinned_bisimulation)] >>
  simp[] >>
  `!gift a. rpa_pin G env p past (xs,gift ++ fs) = RPOOpen (RPOField a) <=>
           set ds SUBSET set gift /\ a = addr`
     by (simp[rpa_pin_def] >> metis_tac[rac_exposes]) >>
  simp[GSYM rac_minimum_domain] >> metis_tac[]
QED

