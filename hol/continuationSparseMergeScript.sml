Theory continuationSparseMerge
Ancestors finite_map pred_set option pair

(* A slot is an issued natural number. Holes remain available for later
   allocation. Within a dictionary, one continuation signature has one ID.
   Checking a pair of finite dictionaries only inspects occupied entries. *)
Definition csm_agree_def:
  csm_agree (p : num |-> 'a) q <=>
    FEVERY (λ(i,x). FEVERY (λ(j,y). i = j <=> x = y) q) p
End

Theorem csm_agree_reads:
  csm_agree p q <=>
  !i x j y. FLOOKUP p i = SOME x /\ FLOOKUP q j = SOME y ==> (i = j <=> x = y)
Proof simp[csm_agree_def,FEVERY_ALL_FLOOKUP] >> metis_tac[]
QED

(* One obstruction assigns different signatures to the same occupied ID.
   The other assigns different IDs to the same signature. *)
Theorem csm_conflicts:
  ~csm_agree p q <=>
  (?i x y. FLOOKUP p i = SOME x /\ FLOOKUP q i = SOME y /\ x <> y) \/
  (?i j x. FLOOKUP p i = SOME x /\ FLOOKUP q j = SOME x /\ i <> j)
Proof simp[csm_agree_reads] >> metis_tac[]
QED

Definition csm_merge_def:
  csm_merge p q =
    if csm_agree p p /\ csm_agree q q /\ csm_agree p q then SOME (FUNION p q)
    else NONE
End

Theorem csm_merge_exact:
  csm_merge p q = SOME joined <=>
  csm_agree p p /\ csm_agree q q /\ csm_agree p q /\ joined = FUNION p q
Proof rw[csm_merge_def] >> metis_tac[]
QED

Theorem csm_possible:
  IS_SOME (csm_merge p q) <=> csm_agree p p /\ csm_agree q q /\ csm_agree p q
Proof rw[csm_merge_def] >> metis_tac[]
QED

Triviality csm_union_reads:
  csm_agree p q ==>
  (FLOOKUP (FUNION p q) i = SOME x <=> FLOOKUP p i = SOME x \/ FLOOKUP q i = SOME x)
Proof
  simp[csm_agree_reads,FLOOKUP_FUNION] >> Cases_on `FLOOKUP p i` >> simp[] >>
  metis_tac[]
QED

Theorem csm_preserves:
  csm_merge p q = SOME joined ==>
  p SUBMAP joined /\ q SUBMAP joined /\ csm_agree joined joined /\
  (!i. FLOOKUP joined i = NONE <=> FLOOKUP p i = NONE /\ FLOOKUP q i = NONE)
Proof
  simp[csm_merge_exact] >> strip_tac >> gvs[] >>
  simp[SUBMAP_FLOOKUP_EQN,csm_union_reads,csm_agree_reads,FLOOKUP_FUNION] >>
  fs[csm_agree_reads] >> rpt strip_tac >>
  BasicProvers.every_case_tac >> fs[] >> metis_tac[]
QED

(* A strict common extension may reserve additional slots. The successful
   merge is the least such extension; its domain contains exactly the union
   of the allocated IDs. *)
Theorem csm_least:
  csm_merge p q = SOME joined ==>
  FDOM joined = FDOM p UNION FDOM q /\
  (!other. p SUBMAP other /\ q SUBMAP other ==> joined SUBMAP other)
Proof
  simp[csm_merge_exact] >> strip_tac >> gvs[] >>
  simp[SUBMAP_FLOOKUP_EQN,csm_union_reads] >> metis_tac[]
QED

Theorem csm_strict_extension:
  IS_SOME (csm_merge p q) <=>
  ?other. csm_agree other other /\ p SUBMAP other /\ q SUBMAP other
Proof
  eq_tac
  >- (Cases_on `csm_merge p q` >> simp[] >> metis_tac[csm_preserves]) >>
  simp[csm_possible,csm_agree_reads,SUBMAP_FLOOKUP_EQN] >> metis_tac[]
QED

Theorem csm_unique_union:
  csm_merge p q = SOME joined /\
  p SUBMAP other /\ q SUBMAP other /\ FDOM other = FDOM p UNION FDOM q ==>
  other = joined
Proof
  strip_tac >>
  `joined SUBMAP other /\ FDOM joined = FDOM other` by metis_tac[csm_least] >>
  metis_tac[EQ_FDOM_SUBMAP]
QED

Theorem csm_rejects:
  csm_agree p p /\ csm_agree q q ==>
  (csm_merge p q = NONE <=>
   (?i x y. FLOOKUP p i = SOME x /\ FLOOKUP q i = SOME y /\ x <> y) \/
   (?i j x. FLOOKUP p i = SOME x /\ FLOOKUP q j = SOME x /\ i <> j))
Proof strip_tac >> simp[GSYM csm_conflicts] >> rw[csm_merge_def]
QED

Theorem csm_symmetric:
  csm_merge p q = csm_merge q p
Proof
  `csm_agree p q <=> csm_agree q p` by (simp[csm_agree_reads] >> metis_tac[]) >>
  Cases_on `csm_agree p p /\ csm_agree q q /\ csm_agree p q`
  >- (fs[] >> simp[csm_merge_def,fmap_eq_flookup] >> qx_gen_tac `k` >>
      Cases_on `FLOOKUP p k` >> Cases_on `FLOOKUP q k` >>
      simp[FLOOKUP_FUNION] >> metis_tac[csm_agree_reads]) >>
  `~(csm_agree q q /\ csm_agree p p /\ csm_agree q p)` by metis_tac[] >>
  simp[csm_merge_def]
QED
