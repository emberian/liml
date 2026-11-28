Theory receiptRepairResidual
Ancestors
  receiptRepairAntichain dependentRepairSupport list rich_list pred_set

(* Discharged clauses disappear as a whole. A single held receipt may
   discharge several clauses, including clauses with different other options. *)
Definition rrr_after_def:
  rrr_after (held:num list) (p:num list list) =
    FILTER (λc. ~EXISTS (λt. MEM t held) c) p
End

Theorem rrr_after_exact:
  rrp_funds (rrr_after held p) b <=> rrp_funds p (set held UNION b)
Proof simp[rrr_after_def,rrp_funds_def,MEM_FILTER,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >> metis_tac[]
QED

Theorem rrr_after_comp:
  rrr_after k (rrr_after h p) = rrr_after (h ++ k) p
Proof
  simp[rrr_after_def,FILTER_FILTER] >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >> metis_tac[]
QED

(* Conjunction concatenates requirements. Disjunction distributes each
   clause in one plan over every clause in the other. *)
Definition rrr_either_def:
  rrr_either (p:num list list) (q:num list list) =
    FLAT (MAP (λc. MAP (λd. c ++ d) q) p)
End

Theorem rrr_and_exact:
  rrp_funds (p ++ q) s <=> rrp_funds p s /\ rrp_funds q s
Proof simp[rrp_funds_def] >> metis_tac[]
QED

Theorem rrr_either_clauses:
  MEM c (rrr_either p q) <=> ?x y. MEM x p /\ MEM y q /\ c = x ++ y
Proof simp[rrr_either_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem rrr_either_exact:
  rrp_funds (rrr_either p q) s <=> rrp_funds p s \/ rrp_funds q s
Proof simp[rrp_funds_def,rrr_either_clauses] >> metis_tac[MEM_APPEND]
QED

(* Repeated occurrences of the same alternative encode a forced token just
   like a length-one clause. FILTER is intentionally list based: its set of
   results has the logical significance. *)
Definition rrr_forced_def:
  rrr_forced (p:num list list) =
    FILTER (λt. EXISTS (λc. MEM t c /\ EVERY (λu. u = t) c) p) (nub (FLAT p))
End

Theorem rrr_forced_exact:
  MEM t (rrr_forced p) <=>
    ?c. MEM c p /\ MEM t c /\ !u. MEM u c ==> u = t
Proof simp[rrr_forced_def,MEM_FILTER,MEM_nub,MEM_FLAT,EXISTS_MEM,EVERY_MEM] >>
  metis_tac[]
QED

Theorem rrr_forced_after:
  set (rrr_forced (rrr_after h p)) = set (rrr_forced p) DIFF set h
Proof
  simp[EXTENSION,rrr_forced_exact,rrr_after_def,MEM_FILTER,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >>
  metis_tac[]
QED

Theorem rrr_satisfiable:
  (?s. rrp_funds p s) <=> ~MEM [] p
Proof
  eq_tac >> strip_tac
  >- (fs[rrp_funds_def] >> metis_tac[MEM]) >>
  qexists_tac `UNIV` >> simp[rrp_funds_def] >>
  rpt strip_tac >> Cases_on `cl` >> fs[] >> metis_tac[]
QED

Theorem rrr_forced_in:
  rrp_funds p b ==> set (rrr_forced p) SUBSET b
Proof simp[SUBSET_DEF,rrr_forced_exact,rrp_funds_def] >> metis_tac[]
QED

(* If a token is not forced, the full bank minus that token is lawful.
   A finite avoiding bank is obtained simply by restricting to FLAT p. *)
Theorem rrr_avoid:
  ~MEM [] p ==>
    (rrp_funds p (UNIV DELETE t) <=> ~MEM t (rrr_forced p))
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (drule rrr_forced_in >> simp[SUBSET_DEF] >> metis_tac[]) >>
  simp[rrp_funds_def] >> rpt strip_tac >>
  `?u. MEM u cl` by (Cases_on `cl` >> fs[] >> metis_tac[]) >>
  fs[rrr_forced_exact] >> metis_tac[]
QED

Theorem rrr_avoid_finite:
  ~MEM [] p ==>
    (rrp_funds p (set (FLAT p) DELETE t) <=> ~MEM t (rrr_forced p))
Proof
  `set (FLAT p) DELETE t = (UNIV DELETE t) INTER set (FLAT p)`
    by SET_TAC[] >>
  simp[rrp_funds_restrict,rrr_avoid]
QED

Definition rrr_least_def:
  rrr_least p m <=> rrp_funds p m /\ !b. rrp_funds p b ==> m SUBSET b
End

Theorem rrr_least_exact:
  rrr_least p m <=>
    m = set (rrr_forced p) /\ rrp_authorizes p (rrr_forced p)
Proof
  eq_tac
  >- (simp[rrr_least_def] >> strip_tac >>
      `~MEM [] p` by metis_tac[rrr_satisfiable] >>
      `set (rrr_forced p) SUBSET m` by metis_tac[rrr_forced_in] >>
      `m SUBSET set (rrr_forced p)` by
        (rw[SUBSET_DEF] >> CCONTR_TAC >>
         `rrp_funds p (UNIV DELETE x)` by metis_tac[rrr_avoid] >>
         `m SUBSET (UNIV DELETE x)` by metis_tac[] >>
         fs[SUBSET_DEF] >> metis_tac[]) >>
      metis_tac[SUBSET_ANTISYM]) >>
  simp[rrr_least_def] >> metis_tac[rrr_forced_in]
QED

Theorem rrr_extract:
  rrp_funds p b ==>
    ?m. drs_min UNIV (rrp_funds p) m /\ m SUBSET b
Proof
  strip_tac >>
  `rrp_funds p (b INTER set (FLAT p))` by simp[rrp_funds_restrict] >>
  `FINITE (b INTER set (FLAT p))` by metis_tac[INTER_SUBSET,SUBSET_FINITE,FINITE_LIST_TO_SET] >>
  `?m. drs_min UNIV (rrp_funds p) m /\ m SUBSET b INTER set (FLAT p)`
    by metis_tac[drs_extract,SUBSET_UNIV] >>
  metis_tac[INTER_SUBSET,SUBSET_TRANS]
QED

Theorem rrr_least_unique_min:
  (?m. rrr_least p m) <=> ?!m. drs_min UNIV (rrp_funds p) m
Proof
  simp[EXISTS_UNIQUE_THM] >> eq_tac
  >- (strip_tac >>
      `drs_min UNIV (rrp_funds p) m`
        by (fs[rrr_least_def,drs_min_def,PSUBSET_DEF] >>
            metis_tac[SUBSET_ANTISYM]) >>
      `!u. drs_min UNIV (rrp_funds p) u ==> u = m`
        by metis_tac[drs_min_def,drs_antichain,rrr_least_def] >>
      metis_tac[]) >>
  strip_tac >> qexists_tac `m` >> simp[rrr_least_def] >>
  metis_tac[rrr_extract,drs_min_def]
QED

Theorem rrr_intersection_exact:
  ~MEM [] p ==>
    ((!a b. rrp_funds p a /\ rrp_funds p b ==> rrp_funds p (a INTER b)) <=>
     ?m. rrr_least p m)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (`?m. drs_min UNIV (rrp_funds p) m` by metis_tac[rrr_extract,rrr_satisfiable] >>
      qexists_tac `m` >> simp[rrr_least_def] >>
      `rrp_funds p m` by metis_tac[drs_min_def] >> simp[] >>
      rpt strip_tac >>
      `rrp_funds p (m INTER b)` by metis_tac[] >>
      `m INTER b = m` by metis_tac[drs_min_def,PSUBSET_DEF,INTER_SUBSET] >>
      metis_tac[INTER_SUBSET]) >>
  rpt strip_tac >>
  `m SUBSET a INTER b` by fs[rrr_least_def,SUBSET_INTER] >>
  fs[rrr_least_def,rrp_funds_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem rrr_residual_unique:
  (?!m. drs_min UNIV (rrp_funds (rrr_after h p)) m) <=>
  rrp_authorizes p (h ++ rrr_forced p)
Proof
  simp[GSYM rrr_least_unique_min,rrr_least_exact,rrr_after_exact,
       rrr_forced_after,LIST_TO_SET_APPEND] >>
  `set h UNION (set (rrr_forced p) DIFF set h) = set h UNION set (rrr_forced p)`
    by SET_TAC[] >> simp[]
QED

Theorem rrr_shared_receipt:
  rrr_forced [[1;2];[2;3];[5;5]] = [5] /\
  ~rrp_authorizes [[1;2];[2;3];[5;5]] [5] /\
  rrr_after [2] [[1;2];[2;3];[5;5]] = [[5;5]] /\
  rrp_authorizes [[1;2];[2;3];[5;5]] [2;5]
Proof EVAL_TAC
QED

(* A certificate of ambiguity can be obtained without listing the antichain.
   Find one minimal bank, choose a token in it that is not forced, then find
   a second minimal bank while excluding this token from the whole inventory. *)
Definition rrr_alternatives_def:
  rrr_alternatives p =
    case rrp_witness p (FLAT p) of
      NONE => NONE
    | SOME a =>
      case FIND (λt. ~MEM t (rrr_forced p)) a of
        NONE => NONE
      | SOME t =>
          OPTION_MAP (λb. (a,b))
            (rrp_witness p (FILTER (λu. u <> t) (FLAT p)))
End

Triviality rrr_spare_none:
  !a. FIND (λt. ~MEM t (rrr_forced p)) a = NONE <=>
      set a SUBSET set (rrr_forced p)
Proof Induct >> simp[FIND_thm] >> rw[] >> simp[]
QED

Triviality rrr_spare_some:
  !a. FIND (λt. ~MEM t (rrr_forced p)) a = SOME x ==>
      MEM x a /\ ~MEM x (rrr_forced p)
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality rrr_inventory:
  rrp_authorizes p (FLAT p) <=> ~MEM [] p
Proof
  simp[GSYM rrr_satisfiable] >> eq_tac >> strip_tac >- metis_tac[] >>
  `rrp_funds p (s INTER set (FLAT p))` by fs[rrp_funds_restrict] >>
  fs[rrp_funds_def] >> metis_tac[IN_INTER]
QED

Theorem rrr_alternatives_exact:
  IS_SOME (rrr_alternatives p) <=>
    ~MEM [] p /\ ~rrp_authorizes p (rrr_forced p)
Proof
  mp_tac (Q.SPECL [`p`,`FLAT p`]
    (Q.GENL [`plan`,`bank`] rrp_witness_exists)) >>
  Cases_on `rrp_witness p (FLAT p)` >> simp[rrr_alternatives_def,rrr_inventory] >>
  strip_tac >> imp_res_tac rrp_witness_sound >>
  Cases_on `FIND (λt. ~MEM t (rrr_forced p)) x` >> simp[]
  >- (`set x SUBSET set (rrr_forced p)` by metis_tac[rrr_spare_none] >>
      fs[rrp_minimal_exact,rrp_funds_def,SUBSET_DEF] >> metis_tac[]) >>
  rename1 `FIND _ x = SOME t` >>
  `MEM t x /\ ~MEM t (rrr_forced p)` by metis_tac[rrr_spare_some] >>
  simp[optionTheory.IS_SOME_MAP,rrp_witness_exists,drs_filter_delete,rrr_avoid_finite] >>
  strip_tac >>
  `set (rrr_forced p) PSUBSET set x` by
    (simp[PSUBSET_MEMBER] >> metis_tac[rrr_forced_in,rrp_minimal_exact]) >>
  metis_tac[rrp_minimal_exact]
QED

Theorem rrr_alternatives_sound:
  rrr_alternatives p = SOME (a,b) ==>
    rrp_minimal p a /\ rrp_minimal p b /\
    set a <> set b /\ ~rrp_funds p (set a INTER set b)
Proof
  simp[rrr_alternatives_def,AllCaseEqs(),PULL_EXISTS,optionTheory.OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[] >>
  imp_res_tac rrp_witness_sound >> imp_res_tac rrr_spare_some >>
  fs[drs_filter_delete,rrp_minimal_exact,SUBSET_DEF,EXTENSION,PSUBSET_MEMBER] >>
  metis_tac[IN_INTER,IN_DELETE]
QED

Theorem rrr_shared_alternatives:
  rrr_alternatives [[1;2];[2;3];[5;5]] = SOME ([2;5],[1;3;5]) /\
  rrr_alternatives (rrr_after [2] [[1;2];[2;3];[5;5]]) = NONE
Proof EVAL_TAC
QED

Theorem rrr_intersection_check:
  ~MEM [] p ==>
    ((!a b. rrp_funds p a /\ rrp_funds p b ==> rrp_funds p (a INTER b)) <=>
     rrp_authorizes p (rrr_forced p))
Proof simp[rrr_intersection_exact,rrr_least_exact]
QED
