Theory presentedClockMergePrior
Ancestors presentedClockGrowth fiberQuantifierSummary fiberQuantifierConstraints fiberQuantifierEvidence alist list option

(* An index in rows can include its branch, local occurrence and citation.
   source r identifies the Boolean property variable at that paid point.
   target r identifies the receiving class. An admitted historical ledger
   can correlate variables across the branch boundary. *)
Definition pcu_safe_def:
  pcu_safe claims p rows target source <=>
    !v. fqg_ok claims p v ==> pcg_consistent rows target (v o source)
End
Theorem pcu_independent:
  (!v:'s -> bool. pcg_consistent rows target (v o source)) <=>
  pcg_consistent rows target source
Proof
  simp[pcg_consistent_def] >> eq_tac >> rpt strip_tac
  >- (qpat_assum `!v x y. _` (qspecl_then [`λs. s = source x`,`x`,`y`] mp_tac) >>
      impl_tac >- simp[] >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED
Definition pcu_anchor_def:
  pcu_anchor rows target c = THE (ALOOKUP (MAP (λx. (target x,x)) rows) c)
End
Theorem pcu_anchor_row:
  MEM x rows ==> MEM (pcu_anchor rows target (target x)) rows /\
                 target (pcu_anchor rows target (target x)) = target x
Proof
  strip_tac >> Cases_on `ALOOKUP (MAP (λr. (target r,r)) rows) (target x)`
  >- (fs[ALOOKUP_FAILS,MEM_MAP] >> metis_tac[]) >>
  simp[pcu_anchor_def] >> drule ALOOKUP_MEM >> simp[MEM_MAP]
QED
Theorem pcu_anchor_agreement:
  pcg_consistent rows target read <=>
  !x. MEM x rows ==> read (pcu_anchor rows target (target x)) = read x
Proof simp[pcg_consistent_def] >> metis_tac[pcu_anchor_row]
QED
Definition pcu_try_def:
  pcu_try claims p l r b = fqg_find T [r] (FQGClaim T [l] b :: claims) p (~b)
End
Theorem pcu_try_model:
  pcu_try claims p l r b = SOME v ==> fqg_ok claims p v /\ v l = b /\ v r = ~b
Proof simp[pcu_try_def] >> strip_tac >> drule fqg_find_sound >> simp[fqg_ok_def,fqg_true_def,fqev_eval_def] >> metis_tac[]
QED
Theorem pcu_try_exact:
  IS_SOME (pcu_try claims p l r b) <=> ?v. fqg_ok claims p v /\ v l = b /\ v r = ~b
Proof simp[pcu_try_def,fqg_find_exact,fqg_ok_def,fqg_true_def,fqev_eval_def] >> metis_tac[]
QED
Theorem pcu_try_constraints:
  IS_SOME (pcu_try claims p l r b) <=>
  ?v. fql_sat (fql_solver (FQGClaim T [r] (~b) :: FQGClaim T [l] b :: claims) p) v
Proof simp[pcu_try_def,fql_possible]
QED
Definition pcu_differ_def:
  pcu_differ claims p l r =
   if l = r then NONE else
   case pcu_try claims p l r T of SOME v => SOME v | NONE => pcu_try claims p l r F
End
Theorem pcu_differ_model:
  pcu_differ cs p l r = SOME v ==> fqg_ok cs p v /\ v l <> v r
Proof Cases_on `l = r` >> Cases_on `pcu_try cs p l r T` >> simp[pcu_differ_def] >> metis_tac[pcu_try_model]
QED
Theorem pcu_differ_exact:
  IS_SOME (pcu_differ cs p l r) <=> ?v. fqg_ok cs p v /\ v l <> v r
Proof
  Cases_on `l = r` >> simp[pcu_differ_def] >>
  mp_tac (Q.INST [`claims` |-> `cs`,`b` |-> `T`] pcu_try_exact) >>
  mp_tac (Q.INST [`claims` |-> `cs`,`b` |-> `F`] pcu_try_exact) >>
  Cases_on `pcu_try cs p l r T` >> simp[] >> metis_tac[BOOL_CASES_AX]
QED
(* Only compare each receipt with its own class's representative. A single
   returned valuation must simultaneously satisfy all historical summaries. *)
Definition pcu_scan_def:
  pcu_scan claims p anchor_fn target source [] = NONE /\
  pcu_scan claims p anchor_fn target source (x::xs) =
    let a = anchor_fn (target x) in
    case pcu_differ claims p (source a) (source x) of
      SOME v => SOME (a,x,v) | NONE => pcu_scan claims p anchor_fn target source xs
End
Theorem pcu_scan_none:
  !xs. pcu_scan claims p anchor_fn target source xs = NONE <=>
   !x v. MEM x xs /\ fqg_ok claims p v ==> v (source (anchor_fn (target x))) = v (source x)
Proof
  Induct >> simp[pcu_scan_def,LET_THM] >> gen_tac >>
  `IS_SOME (pcu_differ claims p (source (anchor_fn (target h))) (source h)) <=>
   ?v. fqg_ok claims p v /\ v (source (anchor_fn (target h))) <> v (source h)` by simp[pcu_differ_exact] >>
  Cases_on `pcu_differ claims p (source (anchor_fn (target h))) (source h)` >>
  fs[RIGHT_AND_OVER_OR,DISJ_IMP_THM,FORALL_AND_THM] >> metis_tac[]
QED
Theorem pcu_scan_sound:
  !xs a x v. pcu_scan claims p anchor_fn target source xs = SOME (a,x,v) ==>
    MEM x xs /\ a = anchor_fn (target x) /\ fqg_ok claims p v /\ v (source a) <> v (source x)
Proof
  Induct >> simp[pcu_scan_def,LET_THM] >> gen_tac >>
  Cases_on `pcu_differ claims p (source (anchor_fn (target h))) (source h)` >>
  simp[] >> metis_tac[pcu_differ_model]
QED
Theorem pcu_robust:
  pcu_scan claims p (pcu_anchor rows target) target source rows = NONE <=>
  pcu_safe claims p rows target source
Proof simp[pcu_scan_none,pcu_safe_def,pcu_anchor_agreement] >> metis_tac[]
QED
Theorem pcu_conflict_witness:
  pcu_scan claims p (pcu_anchor rows target) target source rows = SOME (a,x,v) ==>
  MEM a rows /\ MEM x rows /\ target a = target x /\ fqg_ok claims p v /\ v (source a) <> v (source x)
Proof strip_tac >> drule pcu_scan_sound >> metis_tac[pcu_anchor_row]
QED
Datatype:
  pcu_result = PCUInconsistent | PCUSafe | PCUConflict 'a 'a (num->bool)
End
Definition pcu_audit_def:
  pcu_audit claims p rows target source =
    if IS_SOME (fqg_find T [] claims p F) then
      case pcu_scan claims p (pcu_anchor rows target) target source rows of
        NONE => PCUSafe | SOME (a,x,v) => PCUConflict a x v
    else PCUInconsistent
End
Theorem pcu_cases:
  (pcu_audit cs p xs dest src = PCUInconsistent <=> ~?v. fqg_ok cs p v) /\
  (pcu_audit cs p xs dest src = PCUSafe <=> (?v. fqg_ok cs p v) /\ pcu_safe cs p xs dest src) /\
  (pcu_audit cs p xs dest src = PCUConflict a x v ==>
     MEM a xs /\ MEM x xs /\ dest a = dest x /\ fqg_ok cs p v /\ v (src a) <> v (src x))
Proof
  `IS_SOME (fqg_find T [] cs p F) <=> ?u. fqg_ok cs p u` by simp[fqg_find_exact,fqev_eval_def] >>
  Cases_on `IS_SOME (fqg_find T [] cs p F)`
  >- (Cases_on `pcu_scan cs p (pcu_anchor xs dest) dest src xs`
      >- (simp[pcu_audit_def,GSYM pcu_robust] >> metis_tac[]) >>
      PairCases_on `x'` >> simp[pcu_audit_def,GSYM pcu_robust] >> rpt strip_tac >> gvs[] >>
      metis_tac[pcu_conflict_witness]) >> simp[pcu_audit_def] >> metis_tac[]
QED

(* Keys 1 and 2 must each disagree with the same hidden reading 3. The
   historical evidence forces their equality while leaving both values
   unknown. Removing the positive claim about 2 reopens a real conflict. *)
Definition pcu_link_def:
  pcu_link = [FQGClaim T [1;3] T; FQGClaim F [1;3] F;
              FQGClaim F [2;3] F; FQGClaim T [2;3] T]
End
Theorem pcu_correlated:
  pcu_audit pcu_link (K NONE) [1;2] (K ()) I = PCUSafe /\
  fqg_ok pcu_link (K NONE) (λk. k = 3) /\
  fqg_ok pcu_link (K NONE) (λk. k <> 3) /\
  ~pcg_consistent [1;2] (K ()) I /\
  (?v. pcu_audit (TAKE 3 pcu_link) (K NONE) [1;2] (K ()) I = PCUConflict 1 2 v /\
       v 1 /\ ~v 2) /\
  pcu_audit (FQGClaim T [] T :: pcu_link) (K NONE) [] I I = PCUInconsistent
Proof
  EVAL_TAC >> simp[pred_setTheory.SUBSET_ANTISYM_EQ,fqev_fill_def,fqg_set_def]
QED
