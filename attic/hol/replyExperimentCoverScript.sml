Theory replyExperimentCover
Ancestors replyAdaptiveCuts replyExperimentPolicy replyAdaptive replyProtocolObservation
  list rich_list pair arithmetic option pred_set

(* A fresh natural represents the complement of the finite set of constants.
   The comparison relation reflects precisely what a literal guard can see. *)
Definition rec_equal_def:
  rec_equal tags x y <=> !c. MEM c tags ==> (x = c <=> y = c)
End

Definition rec_pick_def:
  rec_pick tags x = if MEM x tags then x else SUC (SUM tags)
End

Definition rec_alphabet_def:
  rec_alphabet tags = nub (tags ++ [SUC (SUM tags)])
End

Triviality rec_bound:
  !tags x. MEM x tags ==> x <= SUM tags
Proof Induct >> simp[SUM] >> rpt strip_tac >> gvs[] >> res_tac >> decide_tac
QED

Theorem rec_pick_class:
  MEM (rec_pick tags x) (rec_alphabet tags) /\ rec_equal tags x (rec_pick tags x)
Proof simp[rec_pick_def,rec_alphabet_def,MEM_nub,rec_equal_def] >> rw[] >>
  metis_tac[rec_bound,DECIDE ``~(SUC n <= n)``]
QED

Theorem rec_fresh_witness:
  ?x. rec_pick tags x <> x /\ rec_equal tags x (rec_pick tags x)
Proof
  qexists_tac `SUC (SUC (SUM tags))` >>
  `~MEM (SUC (SUC (SUM tags))) tags` by metis_tac[rec_bound,DECIDE ``~(SUC (SUC n) <= n)``] >>
  conj_tac >- simp[rec_pick_def] >> metis_tac[rec_pick_class]
QED

Theorem rec_classes_exact:
  rec_equal tags x y <=> rec_pick tags x = rec_pick tags y
Proof
  Cases_on `MEM x tags` >> Cases_on `MEM y tags` >> simp[rec_pick_def,rec_equal_def] >>
  metis_tac[rec_bound,DECIDE ``~(SUC n <= n)``]
QED

Definition rec_move_def[simp]:
  rec_move tags (RPADonate gift) = RPADonate gift /\
  rec_move tags (RPASend x) = RPASend (rec_pick tags x)
End

(* A screen's values and its admission decision are separate obligations.
   Preserving a displayed address alone does not preserve permission to
   submit a particular value there. *)
Definition rec_covered_def:
  rec_covered tags v <=>
    (!xs ys fs. LIST_REL (rec_equal tags) xs ys ==> v (xs,fs) = v (ys,fs)) /\
    (!xs fs addr x. v (xs,fs) = RPOOpen (RPOField addr) ==>
        (rpa_admits fs addr x <=> rpa_admits fs addr (rec_pick tags x)))
End

Triviality rec_related_snoc:
  LIST_REL (rec_equal tags) xs ys ==>
  LIST_REL (rec_equal tags) (xs ++ [x]) (ys ++ [rec_pick tags x])
Proof strip_tac >> irule LIST_REL_APPEND_suff >> simp[rec_pick_class]
QED

Triviality rec_related_refl:
  !xs. LIST_REL (rec_equal tags) xs xs
Proof Induct >> simp[rec_equal_def]
QED

Theorem rec_trace_representatives:
  !ms xs ys fs. rec_covered tags v /\ LIST_REL (rec_equal tags) xs ys ==>
    rpa_trace v (xs,fs) ms = rpa_trace v (ys,fs) (MAP (rec_move tags) ms)
Proof
  Induct >- (simp[rpa_trace_def,rec_covered_def] >> metis_tac[]) >>
  gen_tac >> Cases_on `h` >> rpt strip_tac >>
  `v (xs,fs) = v (ys,fs)` by metis_tac[rec_covered_def] >>
  simp[rpa_trace_def,rpa_next_def] >>
  Cases_on `v (ys,fs)` >> simp[] >> Cases_on `r` >> simp[] >>
  `rpa_admits fs o' n <=> rpa_admits fs o' (rec_pick tags n)`
    by metis_tac[rec_covered_def] >>
  rw[] >> gvs[] >> metis_tac[rec_related_snoc]
QED

Theorem rec_scripts:
  !ms. EVERY (res_allowed (rec_alphabet tags)) (MAP (rec_move tags) ms) /\
       rpa_sends (MAP (rec_move tags) ms) = rpa_sends ms
Proof Induct >> simp[] >> Cases >> simp[rec_pick_class]
QED

Theorem rec_budget_exact:
  rec_covered tags v /\ rec_covered tags w ==>
  (res_agree (rec_alphabet tags) budget v (xs,fs) w (ys,gs) <=>
    !ms. rpa_sends ms <= budget ==>
      rpa_trace v (xs,fs) ms = rpa_trace w (ys,gs) ms)
Proof
  strip_tac >> simp[res_agree_def] >> eq_tac >> strip_tac
  >- (rpt strip_tac >> first_x_assum (qspec_then `MAP (rec_move tags) ms` mp_tac) >>
      simp[rec_scripts] >> metis_tac[rec_trace_representatives,rec_related_refl]) >>
  metis_tac[]
QED

Theorem rec_all_sends:
  rec_covered tags v /\ rec_covered tags w ==>
  (rac_same v (xs,fs) w (ys,gs) <=>
   !budget. res_agree (rec_alphabet tags) budget v (xs,fs) w (ys,gs))
Proof simp[rac_same_def,rec_budget_exact] >> metis_tac[LESS_EQ_REFL]
QED

(* A ground field can tell apart two values ignored by the source guards:
   one may be funded here while the other is refused. At a paired state
   include precisely the live witnesses at that address on either cut. *)
Definition rec_field_values_def:
  rec_field_values NONE fs = [] /\
  rec_field_values (SOME (r,k)) fs = MAP (SND o SND)
       (FILTER (λ(a,b,x). a = r /\ b = k) fs)
End

Theorem rec_field_members:
  MEM x (rec_field_values (SOME (r,k)) fs) <=> rpa_admits fs (SOME (r,k)) x
Proof simp[rec_field_values_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Definition rec_local_tags_def:
  rec_local_tags tags addr fs gs = tags ++ rec_field_values addr fs ++ rec_field_values addr gs
End

Theorem rec_joint_admission:
  let bs = rec_local_tags tags addr fs gs; y = rec_pick bs x in
    MEM y (rec_alphabet bs) /\ rec_equal tags x y /\
    (rpa_admits fs addr x <=> rpa_admits fs addr y) /\
    (rpa_admits gs addr x <=> rpa_admits gs addr y)
Proof
  simp[LET_THM,rec_pick_class] >>
  `rec_equal (rec_local_tags tags addr fs gs) x
     (rec_pick (rec_local_tags tags addr fs gs) x)` by simp[rec_pick_class] >>
  fs[rec_equal_def,rec_local_tags_def] >>
  Cases_on `addr` >> simp[] >> TRY (PairCases_on `x'`) >>
  fs[rec_field_members] >> metis_tac[]
QED

Triviality rec_lift_send:
  let tags = rec_local_tags guard addr fs gs in
  (!a. MEM a (rec_alphabet tags) ==>
      (rpa_admits fs addr a <=> rpa_admits gs addr a) /\
      (rpa_admits fs addr a ==> P a)) /\
  (!x. P (rec_pick tags x) ==> P x) ==>
  (rpa_admits fs addr x <=> rpa_admits gs addr x) /\
  (rpa_admits fs addr x ==> P x)
Proof
  simp[LET_THM] >> strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM]
     (Q.INST [`tags` |-> `guard`] rec_joint_admission)) >>
  metis_tac[]
QED

(* The partition may change with both live cuts and every pair of prefixes.
   The invariant need only be closed under replacing an outside value by
   its representative at this particular open state. *)
Theorem rec_local_coinduction:
  (!xs fs ys gs. R (xs,fs) (ys,gs) ==>
    v (xs,fs) = w (ys,gs) /\
    (!gift. R (xs,gift ++ fs) (ys,gift ++ gs)) /\
    !addr. v (xs,fs) = RPOOpen (RPOField addr) ==>
      let tags = rec_local_tags (guards xs fs ys gs) addr fs gs in
        (!a. MEM a (rec_alphabet tags) ==>
           (rpa_admits fs addr a <=> rpa_admits gs addr a) /\
           (rpa_admits fs addr a ==> R (xs ++ [a],fs) (ys ++ [a],gs))) /\
        (!x. R (xs ++ [rec_pick tags x],fs) (ys ++ [rec_pick tags x],gs) ==>
             R (xs ++ [x],fs) (ys ++ [x],gs))) ==>
  !l r. R l r ==> rac_same v l w r
Proof
  strip_tac >> match_mp_tac rac_coinduction >>
  rpt gen_tac >> PairCases_on `l` >> PairCases_on `r` >> strip_tac >>
  qpat_x_assum `!xs fs ys gs. _` (qspecl_then [`l0`,`l1`,`r0`,`r1`] mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >> asm_simp_tac (srw_ss()) [] >>
  Cases >> simp[rpa_next_def] >> Cases_on `w (r0,r1)` >> simp[] >>
  Cases_on `r` >> simp[] >>
  qpat_x_assum `!addr. _` (qspec_then `o'` mp_tac) >>
  simp[LET_THM] >> strip_tac >>
  qspecl_then [`λa. R (l0 ++ [a],l1) (r0 ++ [a],r1)`,
    `guards l0 l1 r0 r1`, `o'`, `l1`, `r1`, `n`]
    (mp_tac o BETA_RULE o SIMP_RULE (srw_ss()) [LET_THM])
    (Q.GENL [`P`,`guard`,`addr`,`fs`,`gs`,`x`] rec_lift_send) >>
  simp[] >> strip_tac >> Cases_on `rpa_admits l1 o' n` >> gvs[]
QED
