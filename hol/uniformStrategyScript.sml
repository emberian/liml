Theory uniformStrategy
Ancestors
  list option pair alist

(* A guard tests the action chosen by a resident from its observation. A
   finite menu is a disjunction of guarded branches; adversarial replies
   and simultaneously possible hidden initial states use conjunction.
   Observation identifiers may name arbitrary observable histories. *)
Datatype:
  uscenario = USStop bool | USGuard num num uscenario |
              USAny uscenario uscenario | USAll uscenario uscenario
End

Definition us_holds_def:
  us_holds pol (USStop b) = b /\
  us_holds pol (USGuard k a t) = (pol k = a /\ us_holds pol t) /\
  us_holds pol (USAny t u) = (us_holds pol t \/ us_holds pol u) /\
  us_holds pol (USAll t u) = (us_holds pol t /\ us_holds pol u)
End

Definition us_matches_def:
  us_matches (pol:num -> num) row = EVERY (λ(k,a). pol k = a) row
End

(* Each row is a partial policy sufficient for its branch. Returning to an
   earlier observation checks the old decision, including across opponents. *)
Definition us_put_def:
  us_put (k:num) (a:num) (row:(num # num) list) =
    if EVERY (λ(j,b). j <> k \/ b = a) row then
      SOME ((k,a)::FILTER (λ(j,b). j <> k) row)
    else NONE
End

Definition us_merge_def:
  us_merge [] ys = SOME ys /\
  us_merge ((k,a)::xs) ys =
    case us_put k a ys of NONE => NONE | SOME zs => us_merge xs zs
End

Definition us_keep_def:
  us_keep [] = [] /\
  us_keep (NONE::xs) = us_keep xs /\
  us_keep (SOME x::xs) = x::us_keep xs
End

Definition us_attach_def:
  us_attach k a rows = us_keep (MAP (us_put k a) rows)
End
Definition us_pair_def:
  us_pair x ys = us_keep (MAP (us_merge x) ys)
End
Definition us_product_def:
  us_product xs ys = FLAT (MAP (λx. us_pair x ys) xs)
End

Definition us_candidates_def:
  us_candidates (USStop b) = (if b then [[]] else []) /\
  us_candidates (USGuard k a t) = us_attach k a (us_candidates t) /\
  us_candidates (USAny t u) = us_candidates t ++ us_candidates u /\
  us_candidates (USAll t u) = us_product (us_candidates t) (us_candidates u)
End
Definition us_pick_def:
  us_pick [] = NONE /\ us_pick (x::xs) = SOME x
End
Definition us_solve_def:
  us_solve t = us_pick (us_candidates t)
End

Theorem us_put_matches:
  (?row. us_put k a xs = SOME row /\ us_matches f row) <=>
  f k = a /\ us_matches f xs
Proof
  simp[us_put_def,us_matches_def,EVERY_MEM,MEM_FILTER,FORALL_PROD] >>
  Cases_on `!p_1 p_2. MEM (p_1,p_2) xs ==> p_1 <> k \/ p_2 = a` >>
  fs[] >> metis_tac[]
QED

Theorem us_merge_matches:
  !xs ys. (?row. us_merge xs ys = SOME row /\ us_matches f row) <=>
    us_matches f xs /\ us_matches f ys
Proof
  Induct >- simp[us_merge_def,us_matches_def] >>
  gen_tac >> PairCases_on `h` >> gen_tac >>
  mp_tac (Q.INST [`k` |-> `h0`, `a` |-> `h1`, `xs` |-> `ys`] us_put_matches) >>
  Cases_on `us_put h0 h1 ys` >> asm_simp_tac (srw_ss()) [us_merge_def] >>
  simp[Once us_matches_def,SimpLHS] >>
  fs[us_matches_def] >> metis_tac[]
QED

Theorem us_mem_keep[simp]:
  !xs x. MEM x (us_keep xs) <=> MEM (SOME x) xs
Proof
  Induct >> simp[us_keep_def] >> Cases >> simp[us_keep_def]
QED

Theorem us_mem_attach:
  MEM v (us_attach k a xs) <=> ?u. MEM u xs /\ us_put k a u = SOME v
Proof simp[us_attach_def,MEM_MAP] >> metis_tac[]
QED

Theorem us_mem_pair:
  MEM v (us_pair u ys) <=> ?z. MEM z ys /\ us_merge u z = SOME v
Proof simp[us_pair_def,MEM_MAP] >> metis_tac[]
QED

Theorem us_mem_product:
  MEM v (us_product xs ys) <=>
    ?u z. MEM u xs /\ MEM z ys /\ us_merge u z = SOME v
Proof simp[us_product_def,MEM_FLAT,MEM_MAP] >> metis_tac[us_mem_pair]
QED

Theorem us_candidates_exact:
  !t. us_holds f t <=> ?row. MEM row (us_candidates t) /\ us_matches f row
Proof
  Induct >> simp[us_holds_def,us_candidates_def]
  >- (Cases_on `b` >> simp[us_matches_def])
  >- (simp[us_mem_attach] >> metis_tac[us_put_matches])
  >- metis_tac[]
  >> simp[us_mem_product] >> metis_tac[us_merge_matches]
QED

Definition us_consistent_def:
  us_consistent (row:(num # num) list) = ALL_DISTINCT (MAP FST row)
End

Theorem us_put_consistent:
  us_put k a xs = SOME row /\ us_consistent xs ==> us_consistent row
Proof
  `MAP FST (FILTER (λ(j,b:num). j <> k) xs) =
   FILTER (λj. j <> k) (MAP FST xs)` by
    (Induct_on `xs` >> simp[] >> gen_tac >> PairCases_on `h` >> simp[] >>
     rw[] >> simp[]) >>
  rw[us_put_def,us_consistent_def] >> gvs[MEM_FILTER,FILTER_ALL_DISTINCT]
QED

Theorem us_merge_consistent:
  !xs ys row. us_merge xs ys = SOME row /\ us_consistent ys ==> us_consistent row
Proof
  Induct >> simp[us_merge_def] >> gen_tac >> PairCases_on `h` >> rw[us_merge_def] >>
  Cases_on `us_put h0 h1 ys` >> gvs[] >> metis_tac[us_put_consistent]
QED

Theorem us_candidates_consistent:
  !t row. MEM row (us_candidates t) ==> us_consistent row
Proof
  Induct >> simp[us_candidates_def]
  >- (Cases_on `b` >> simp[us_consistent_def])
  >- (simp[us_mem_attach] >> metis_tac[us_put_consistent])
  >- metis_tac[]
  >> simp[us_mem_product] >> metis_tac[us_merge_consistent]
QED

Definition us_policy_def:
  us_policy row (k:num) = case ALOOKUP row k of NONE => 0n | SOME a => a
End

Theorem us_policy_extends:
  us_consistent row ==> us_matches (us_policy row) row
Proof
  simp[us_matches_def,us_consistent_def,EVERY_MEM,FORALL_PROD,us_policy_def] >>
  rpt strip_tac >> imp_res_tac ALOOKUP_ALL_DISTINCT_MEM >> simp[]
QED

Theorem us_pick_some:
  IS_SOME (us_pick xs) <=> xs <> []
Proof Cases_on `xs` >> simp[us_pick_def]
QED

Theorem us_solve_exists:
  IS_SOME (us_solve t) <=> ?f. us_holds f t
Proof
  simp[us_solve_def,us_pick_some,us_candidates_exact] >>
  Cases_on `us_candidates t` >> simp[] >>
  metis_tac[us_candidates_consistent,us_policy_extends,MEM]
QED

Theorem us_solve_guarantee:
  us_solve t = SOME row ==>
    us_consistent row /\ us_holds (us_policy row) t /\
    !f. us_matches f row ==> us_holds f t
Proof
  simp[us_solve_def] >> Cases_on `us_candidates t` >> simp[us_pick_def] >>
  metis_tac[us_candidates_consistent,us_candidates_exact,us_policy_extends,MEM]
QED
