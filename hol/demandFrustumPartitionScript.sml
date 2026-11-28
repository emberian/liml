Theory demandFrustumPartition
Ancestors arithmetic list pair option pred_set sorting relation

(* Walk from the right so the last original occurrence of each class wins.
   Only survivors carry a value; the transport table carries original indices.
   A failed lookup introduces the current row and points it to itself. *)
Definition dcp_find_def:
  dcp_find same x [] = NONE /\
  dcp_find same x ((j,y)::t) =
    if same x y then SOME j else dcp_find same x t
End

Definition dcp_groups_def:
  dcp_groups same (n:num) [] = ([],[]) /\
  dcp_groups same n (x::xs) =
    let (kept,reps) = dcp_groups same (SUC n) xs in
      case dcp_find same x kept of
        NONE => ((n,x)::kept,n::reps)
      | SOME j => (kept,j::reps)
End

Definition dcp_plan_def:
  dcp_plan same xs =
    let (kept,reps) = dcp_groups same 0 xs in (MAP FST kept,reps)
End

Definition dcp_equiv_on_def:
  dcp_equiv_on same xs <=>
    (!x. MEM x xs ==> same x x) /\
    (!x y. MEM x xs /\ MEM y xs /\ same x y ==> same y x) /\
    (!x y z. MEM x xs /\ MEM y xs /\ MEM z xs /\ same x y /\ same y z ==> same x z)
End

(* Tags in this specification are logical witnesses, never allocated by dcp_plan. *)
Definition dcp_tag_def:
  dcp_tag (n:num) [] = [] /\
  dcp_tag n (x::xs) = (n,x)::dcp_tag (SUC n) xs
End

Triviality dcp_tag_length[simp]:
  !xs n. LENGTH (dcp_tag n xs) = LENGTH xs
Proof Induct >> simp[dcp_tag_def]
QED

Triviality dcp_tag_el:
  !xs n i. i < LENGTH xs ==> EL i (dcp_tag n xs) = (n + i,EL i xs)
Proof Induct >> simp[dcp_tag_def] >> Cases_on `i` >> simp[ADD_CLAUSES]
QED

Triviality dcp_tag_mem:
  MEM (j,y) (dcp_tag n xs) <=> ?i. i < LENGTH xs /\ j = n+i /\ y = EL i xs
Proof csimp[MEM_EL,dcp_tag_el] >> metis_tac[ADD_COMM]
QED

Triviality dcp_find_none:
  !ks. dcp_find same x ks = NONE <=> !j y. MEM (j,y) ks ==> ~same x y
Proof Induct >> simp[dcp_find_def] >> gen_tac >> PairCases_on `h` >> rw[dcp_find_def] >> metis_tac[]
QED

Triviality dcp_find_some:
  !ks j. dcp_find same x ks = SOME j ==> ?y. MEM (j,y) ks /\ same x y
Proof Induct >> simp[dcp_find_def] >> gen_tac >> PairCases_on `h` >> rw[dcp_find_def] >> metis_tac[]
QED

Triviality dcp_groups_source:
  !xs n ks rs. dcp_groups same n xs = (ks,rs) ==>
    !p. MEM p ks ==> MEM p (dcp_tag n xs)
Proof
  Induct >> simp[dcp_groups_def,dcp_tag_def] >> rpt gen_tac >>
  Cases_on `dcp_groups same (SUC n) xs` >>
  Cases_on `dcp_find same h q` >> rw[] >> gvs[]
QED

Triviality dcp_groups_sorted:
  !xs n ks rs. dcp_groups same n xs = (ks,rs) ==> SORTED $< (MAP FST ks)
Proof
  Induct >> simp[dcp_groups_def] >> rpt gen_tac >>
  Cases_on `dcp_groups same (SUC n) xs` >>
  Cases_on `dcp_find same h q` >> rw[] >> gvs[SORTED_EQ,transitive_LESS] >>
  rw[MEM_MAP] >> TRY (first_x_assum irule >> metis_tac[]) >>
  PairCases_on `y'` >> drule_all dcp_groups_source >> rw[dcp_tag_mem] >> decide_tac
QED

Triviality dcp_groups_apart:
  !xs n ks rs. dcp_groups same n xs = (ks,rs) /\
    (!x y. MEM x xs /\ MEM y xs /\ same x y ==> same y x) ==>
    !i x j y. MEM (i,x) ks /\ MEM (j,y) ks /\ same x y ==> i = j
Proof
  Induct >> simp[dcp_groups_def] >> rpt gen_tac >>
  Cases_on `dcp_groups same (SUC n) xs` >>
  Cases_on `dcp_find same h q` >> simp[] >> rpt strip_tac >> gvs[] >>
  imp_res_tac dcp_groups_source >> fs[dcp_find_none] >>
  metis_tac[dcp_tag_mem,MEM_EL]
QED

Triviality dcp_groups_transport:
  !xs n ks rs. dcp_groups same n xs = (ks,rs) /\
    (!x. MEM x xs ==> same x x) ==>
    LIST_REL (λp j. FST p <= j /\ ?y. MEM (j,y) ks /\ same (SND p) y)
             (dcp_tag n xs) rs
Proof
  Induct >> simp[dcp_groups_def,dcp_tag_def] >> rpt gen_tac >>
  Cases_on `dcp_groups same (SUC n) xs` >>
  Cases_on `dcp_find same h q` >> rw[] >> gvs[]
  >- (conj_tac >- (qexists_tac `h` >> simp[]) >>
      first_x_assum drule >> simp[LIST_REL_EL_EQN] >> metis_tac[]) >>
  drule dcp_find_some >> strip_tac >> drule_all dcp_groups_source >>
  rw[dcp_tag_mem] >> TRY decide_tac >> metis_tac[]
QED

Triviality dcp_groups_zero_origin:
  dcp_groups same 0 xs = (ks,rs) /\ MEM (j,y) ks ==>
    j < LENGTH xs /\ y = EL j xs
Proof strip_tac >> drule_all dcp_groups_source >> rw[dcp_tag_mem]
QED

Triviality dcp_mem_fst:
  MEM j (MAP FST ks) <=> ?y. MEM (j,y) ks
Proof simp[MEM_MAP,EXISTS_PROD]
QED

Theorem dcp_plan_structure:
  dcp_plan same xs = (kept,reps) ==>
  SORTED $< kept /\ (!j. MEM j kept ==> j < LENGTH xs)
Proof
  Cases_on `dcp_groups same 0 xs` >> simp[dcp_plan_def] >> rw[] >>
  metis_tac[dcp_groups_sorted,dcp_mem_fst,dcp_groups_zero_origin]
QED

Theorem dcp_plan_transport:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs ==>
  LENGTH reps = LENGTH xs /\
  !i. i < LENGTH xs ==>
      i <= EL i reps /\ MEM (EL i reps) kept /\ EL i reps < LENGTH xs /\
      same (EL i xs) (EL (EL i reps) xs)
Proof
  Cases_on `dcp_groups same 0 xs` >> simp[dcp_plan_def] >> strip_tac >> gvs[] >>
  drule_at (Pos hd) dcp_groups_transport >>
  `!x. MEM x xs ==> same x x` by fs[dcp_equiv_on_def] >>
  csimp[LIST_REL_EL_EQN,dcp_tag_el,dcp_mem_fst] >> strip_tac >>
  gen_tac >> strip_tac >> first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
  strip_tac >> drule_all dcp_groups_zero_origin >> metis_tac[]
QED

Theorem dcp_plan_apart:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\
  MEM i kept /\ MEM j kept /\ same (EL i xs) (EL j xs) ==> i = j
Proof
  Cases_on `dcp_groups same 0 xs` >>
  simp[dcp_plan_def] >> strip_tac >> gvs[dcp_mem_fst] >>
  imp_res_tac dcp_groups_zero_origin >> gvs[] >>
  drule_at (Pos hd) dcp_groups_apart >> fs[dcp_equiv_on_def] >> metis_tac[]
QED

(* Equivalence classes, including repetitions at different original indices,
   are exactly the fibers of the returned representative map. *)
Triviality dcp_equiv_square:
  dcp_equiv_on same xs /\ MEM a xs /\ MEM b xs /\ MEM u xs /\ MEM v xs /\
  same a u /\ same b v ==> (same a b <=> same u v)
Proof
  simp[dcp_equiv_on_def] >> strip_tac >>
  `same u a /\ same v b` by metis_tac[] >>
  eq_tac >> strip_tac
  >- (`same u b` by metis_tac[] >> metis_tac[])
  >- (`same a v` by metis_tac[] >> metis_tac[])
QED

Theorem dcp_plan_kernel:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\
  i < LENGTH xs /\ j < LENGTH xs ==>
  (EL i reps = EL j reps <=> same (EL i xs) (EL j xs))
Proof
  strip_tac >> drule_all dcp_plan_transport >> strip_tac >>
  qpat_x_assum `!i. i < LENGTH xs ==> _`
    (fn th => assume_tac (Q.SPEC `i` th) >> assume_tac (Q.SPEC `j` th)) >>
  fs[] >>
  `same (EL i xs) (EL j xs) <=>
   same (EL (EL i reps) xs) (EL (EL j reps) xs)`
    by (irule dcp_equiv_square >> rpt conj_tac >> TRY (qexists_tac `xs`) >> metis_tac[MEM_EL]) >>
  pop_assum (fn th => rewrite_tac[th]) >> eq_tac >> strip_tac
  >- (gvs[dcp_equiv_on_def] >> metis_tac[MEM_EL])
  >- (irule dcp_plan_apart >> metis_tac[])
QED

Theorem dcp_plan_retraction:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\ MEM j kept ==>
  EL j reps = j
Proof
  strip_tac >> drule dcp_plan_structure >> strip_tac >>
  drule_all dcp_plan_transport >> strip_tac >>
  qpat_x_assum `!i. i < LENGTH xs ==> _` (qspec_then `j` mp_tac) >>
  simp[] >> metis_tac[dcp_plan_apart]
QED

Theorem dcp_plan_last:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\
  i < LENGTH xs /\ j < LENGTH xs /\ same (EL i xs) (EL j xs) ==>
  j <= EL i reps
Proof
  strip_tac >> `EL i reps = EL j reps` by metis_tac[dcp_plan_kernel] >>
  drule_all dcp_plan_transport >> metis_tac[]
QED

Theorem dcp_plan_lossless:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\
  (!x y. MEM x xs /\ MEM y xs /\ same x y ==> observe x = observe y) ==>
  MAP (λj. observe (EL j xs)) reps = MAP observe xs
Proof
  strip_tac >> drule_all dcp_plan_transport >> strip_tac >>
  irule LIST_EQ >> simp[] >> rw[] >> simp[EL_MAP] >>
  metis_tac[MEM_EL]
QED

(* Labels on occurrences can distinguish identical input values. Keeping the
   label of the chosen original gives a concrete descent exactly when all
   equivalent occurrences agree. *)
Theorem dcp_plan_descent:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs ==>
  ((?f. !i. i < LENGTH xs ==> label i = f (EL i reps)) <=>
   (!i j. i < LENGTH xs /\ j < LENGTH xs /\ same (EL i xs) (EL j xs) ==>
          label i = label j)) /\
  ((!i. i < LENGTH xs ==> label i = label (EL i reps)) <=>
   (!i j. i < LENGTH xs /\ j < LENGTH xs /\ same (EL i xs) (EL j xs) ==>
          label i = label j))
Proof
  strip_tac >>
  `!i j. i < LENGTH xs /\ j < LENGTH xs /\ same (EL i xs) (EL j xs) ==>
         EL i reps = EL j reps` by metis_tac[dcp_plan_kernel] >>
  drule_all dcp_plan_transport >> strip_tac >>
  conj_tac >> eq_tac >> strip_tac >>
  TRY (qexists_tac `label`) >> metis_tac[]
QED

Theorem dcp_plan_descent_failure:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs ==>
  ((~?f. !i. i < LENGTH xs ==> label i = f (EL i reps)) <=>
   ?i j. i < LENGTH xs /\ j < LENGTH xs /\ same (EL i xs) (EL j xs) /\
         label i <> label j)
Proof strip_tac >> drule_all dcp_plan_descent >> metis_tac[]
QED

(* Any list covering every original class needs at least this many entries.
   Extra or repeated indices in the competing list never weaken the bound. *)
Theorem dcp_plan_minimum:
  dcp_plan same xs = (kept,reps) /\ dcp_equiv_on same xs /\
  (!i. i < LENGTH xs ==> ?j. MEM j cover /\ j < LENGTH xs /\ same (EL i xs) (EL j xs)) ==>
  LENGTH kept <= LENGTH cover
Proof
  strip_tac >> drule dcp_plan_structure >> strip_tac >>
  `set kept SUBSET set (MAP (λj. EL j reps) cover)`
    by (rw[SUBSET_DEF,MEM_MAP] >>
        `x < LENGTH xs /\ EL x reps = x` by metis_tac[dcp_plan_retraction] >>
        qpat_x_assum `!i. i < LENGTH xs ==> ?j. _` (qspec_then `x` mp_tac) >>
        simp[] >> strip_tac >> qexists_tac `j` >> metis_tac[dcp_plan_kernel]) >>
  `ALL_DISTINCT kept`
    by (`irreflexive ($< : num -> num -> bool)` by simp[irreflexive_def] >>
        metis_tac[SORTED_ALL_DISTINCT,transitive_LESS]) >>
  `CARD (set kept) <= CARD (set (MAP (λj. EL j reps) cover))`
    by (irule CARD_SUBSET >> simp[]) >>
  `CARD (set kept) = LENGTH kept` by simp[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  mp_tac (Q.ISPEC `MAP (λj. EL j (reps:num list)) cover` (GEN_ALL CARD_LIST_TO_SET)) >>
  fs[ALL_DISTINCT_CARD_LIST_TO_SET] >> decide_tac
QED

Theorem dcp_plan_example:
  dcp_plan (λx y. x MOD 3 = y MOD 3) [4;2;7;1;5;3;9] =
     ([3;4;6],[3;4;3;3;4;6;6]) /\
  dcp_plan $= ([]:num list) = ([],[])
Proof EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "demandFrustumPartition");
