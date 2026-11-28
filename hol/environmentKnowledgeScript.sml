Theory environmentKnowledge
Ancestors scopedOperationProgram fiberQuantifierEvidence sorting alist arithmetic
          rich_list list option pair pred_set

(* A root stores an immutable list of (method, encoded argument, result word).
   Other methods may carry completely different subject and result types. *)
Definition ek_cells_def:
  ek_cells (m:num) ([]:(num # num # num) list) = [] /\
  ek_cells m ((t,k,v)::rows) =
    if t = m then (k,v)::ek_cells m rows else ek_cells m rows
End

Theorem ek_cells_mem:
  !rows m k v. MEM (k,v) (ek_cells m rows) <=> MEM (m,k,v) rows
Proof
  Induct >> simp[ek_cells_def] >> rpt gen_tac >> PairCases_on `h` >> simp[ek_cells_def] >>
  rw[] >> metis_tac[]
QED

Definition ek_good_def:
  ek_good A (xs:(num # num) list) <=>
    SORTED $< (MAP FST xs) /\
    EVERY (λ(k,v). so_value A k /\ so_value SOBool v) xs
End

Theorem ek_good_keys:
  ek_good A xs ==> ALL_DISTINCT (MAP FST xs)
Proof
  rw[ek_good_def] >> irule SORTED_ALL_DISTINCT >> qexists_tac `$<` >>
  simp[transitive_LESS,relationTheory.irreflexive_def]
QED

Definition ek_find_def:
  ek_find (xs:(num # num) list) k = OPTION_MAP (λv. v = 1) (ALOOKUP xs k)
End

Theorem ek_absent:
  ek_find xs k = NONE <=> ~MEM k (MAP FST xs)
Proof simp[ek_find_def,ALOOKUP_NONE]
QED

Theorem ek_bit:
  ek_good A xs ==>
  (ek_find xs k = SOME b <=> MEM (k,if b then 1 else 0) xs)
Proof
  strip_tac >> imp_res_tac ek_good_keys >>
  `!n. MEM (k,n) xs ==> n <= 1` by
    (fs[ek_good_def,EVERY_MEM,FORALL_PROD,so_value_def] >> metis_tac[]) >>
  `!n. ALOOKUP xs k = SOME n <=> MEM (k,n) xs`
    by metis_tac[ALOOKUP_MEM,ALOOKUP_ALL_DISTINCT_MEM] >>
  Cases_on `b` >> simp[ek_find_def,OPTION_MAP_EQ_SOME] >>
  metis_tac[DECIDE ``!n. n <= 1 /\ n <> 1 ==> n = 0``,DECIDE ``0n <> 1``]
QED

(* Counts preceding entries inside the selected method. This is the insertion
   position in encoded-word order, including the one-past-the-end cut. *)
Definition ek_rank_def:
  ek_rank k (xs:(num # num) list) = LENGTH (FILTER (λx. FST x < k) xs)
End

Triviality ek_bounded_cons:
  (!j. j < SUC n ==> P j) <=> P 0 /\ (!j. j < n ==> P (SUC j))
Proof
  eq_tac >- (strip_tac >> conj_tac >- (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >> gen_tac >> first_x_assum (qspec_then `SUC j` mp_tac) >> simp[]) >> strip_tac >> Cases >> simp[]
QED

Theorem ek_rank_partition:
  !xs i. SORTED $< (MAP FST xs) ==>
    (i = ek_rank k xs <=>
     i <= LENGTH xs /\ !j. j < LENGTH xs ==> (j < i <=> FST (EL j xs) < k))
Proof
  Induct >- simp[ek_rank_def] >>
  Cases_on `h` >> gen_tac >>
  simp[SORTED_EQ,transitive_LESS] >> strip_tac >>
  Cases_on `q < k`
  >- (Cases_on `i` >> simp[ek_bounded_cons,ek_rank_def] >>
      gvs[ek_rank_def]) >>
  `EVERY (λx. ~(FST x < k)) xs` by
    (simp[EVERY_MEM] >> rw[] >>
     `MEM (FST x) (MAP FST xs)` by (simp[MEM_MAP] >> qexists_tac `x` >> simp[]) >>
     res_tac >> decide_tac) >>
  `FILTER (λx. FST x < k) xs = []` by simp[FILTER_EQ_NIL] >>
  Cases_on `i` >> gvs[ek_rank_def,ek_bounded_cons,EVERY_EL]
QED

Theorem ek_rank_alookup:
  !xs. SORTED $< (MAP FST xs) ==>
     OPTION_BIND (oEL (ek_rank k xs) xs)
       (λrow. if FST row = k then SOME (SND row) else NONE) = ALOOKUP xs k
Proof
  Induct >- simp[ek_rank_def,oEL_def] >>
  Cases_on `h` >> simp[SORTED_EQ,transitive_LESS] >> strip_tac >>
  Cases_on `q < k`
  >- (`q <> k` by decide_tac >> gvs[ek_rank_def,oEL_def]) >>
  `EVERY (λx. ~(FST x < k)) xs` by
    (simp[EVERY_MEM] >> rw[] >>
     `MEM (FST x) (MAP FST xs)` by (simp[MEM_MAP] >> qexists_tac `x` >> simp[]) >>
     res_tac >> decide_tac) >>
  `FILTER (λx. FST x < k) xs = []` by simp[FILTER_EQ_NIL] >>
  `~MEM k (MAP FST xs)` by (strip_tac >> res_tac >> decide_tac) >>
  Cases_on `q = k` >> simp[ek_rank_def,oEL_def,ALOOKUP_NONE]
QED

Definition ek_tag_def:
  ek_tag (NONE:bool option) = 0n /\
  ek_tag (SOME b) = if b then 2 else 1
End

Definition ek_pair_def:
  ek_pair (NONE:bool option) = (F,F) /\ ek_pair (SOME b) = (T,b)
End

Theorem ek_tag_injective:
  ek_tag a = ek_tag b <=> a = b
Proof Cases_on `a` >> Cases_on `b` >> simp[ek_tag_def] >> rw[] >> fs[]
QED

Theorem ek_pair_injective:
  ek_pair a = ek_pair b <=> a = b
Proof Cases_on `a` >> Cases_on `b` >> simp[ek_pair_def]
QED

(* Typed input bindings are canonical at the declared argument type; the
   three partial-Boolean outcomes inhabit the resident's existing product. *)
Theorem ek_typed_argument:
  so_one A left = SOME key /\ so_one A right = SOME key ==> left = right
Proof simp[so_one_exact]
QED

Theorem ek_value_leaves:
  !p. so_one (SOPair SOBool SOBool)
        [if FST (ek_pair p) then 1 else 0; if SND (ek_pair p) then 1 else 0] =
      SOME (npair (if FST (ek_pair p) then 1 else 0) (if SND (ek_pair p) then 1 else 0))
Proof
  Cases >> simp[ek_pair_def,so_one_def,so_take_def] >> Cases_on `x` >> simp[]
QED

(* tyid and tableid are supplied by the custodian's canonical serialization.
   No injectivity of the digest over arbitrary payloads is assumed. *)
Definition ek_origin_def:
  ek_origin world root m tyid tableid k i p =
    [131061855489758358753980209n;world;root;m;tyid;tableid;k;i;ek_tag p]
End

Theorem ek_origin_exact:
  ek_origin w r m t d k i p = ek_origin w' r' m' t' d' k' i' p' <=>
  w = w' /\ r = r' /\ m = m' /\ t = t' /\ d = d' /\ k = k' /\ i = i' /\ p = p'
Proof simp[ek_origin_def,ek_tag_injective]
QED

Datatype:
  ek_result = EKWait | EKRefused | EKAnswer (bool option) (num list)
End

(* A missing grant parks the caller. A granted root which cannot be opened,
   or an uninterpretable cell anywhere in the selected method, is an error.
   The table reader can certify absence only after opening the whole method. *)
Definition ek_run_def:
  ek_run A tyid world tables grant k =
    if ~so_value A k then EKRefused else
    case grant of NONE => EKWait | SOME (root,m) =>
      case tables root of NONE => EKRefused | SOME (tableid,rows) =>
        let xs = ek_cells m rows in
          if ek_good A xs then
            EKAnswer (ek_find xs k)
              (ek_origin world root m tyid tableid k (ek_rank k xs) (ek_find xs k))
          else EKRefused
End

Theorem ek_result_exact:
  ek_run A tyid w tables grant k = EKAnswer p receipt <=>
  ?r m d rows. so_value A k /\ grant = SOME(r,m) /\ tables r = SOME(d,rows) /\
    ek_good A (ek_cells m rows) /\ ek_find (ek_cells m rows) k = p /\
    receipt = ek_origin w r m tyid d k (ek_rank k (ek_cells m rows)) p
Proof
  Cases_on `grant` >> simp[ek_run_def,AllCaseEqs()] >>
  PairCases_on `x` >> simp[ek_run_def,AllCaseEqs(),EXISTS_PROD,LET_THM] >>
  metis_tac[]
QED

Theorem ek_wait_exact:
  ek_run A tyid w tables grant k = EKWait <=> so_value A k /\ grant = NONE
Proof simp[ek_run_def,AllCaseEqs(),EXISTS_PROD,LET_THM]
QED

Theorem ek_refused_exact:
  ek_run A tyid w tables grant k = EKRefused <=>
  ~so_value A k \/ ?r m. grant = SOME(r,m) /\
       (tables r = NONE \/ ?d rows. tables r = SOME(d,rows) /\ ~ek_good A (ek_cells m rows))
Proof
  simp[ek_run_def,AllCaseEqs(),EXISTS_PROD,LET_THM] >> metis_tac[option_CASES,PAIR]
QED

Theorem ek_stated_answer:
  ek_run A tyid w tables grant k = EKAnswer (SOME b) receipt <=>
  ?r m d rows. so_value A k /\ grant = SOME(r,m) /\ tables r = SOME(d,rows) /\
    ek_good A (ek_cells m rows) /\ MEM (m,k,if b then 1 else 0) rows /\
    receipt = ek_origin w r m tyid d k (ek_rank k (ek_cells m rows)) (SOME b)
Proof
  rw[ek_result_exact] >> eq_tac >> strip_tac >>
  qexistsl_tac [`r`,`m`,`d`,`rows`] >> simp[] >> metis_tac[ek_bit,ek_cells_mem]
QED

Theorem ek_stated_absence:
  ek_run A tyid w tables grant k = EKAnswer NONE receipt <=>
  ?r m d rows. so_value A k /\ grant = SOME(r,m) /\ tables r = SOME(d,rows) /\
    ek_good A (ek_cells m rows) /\ (!v. ~MEM (m,k,v) rows) /\
    receipt = ek_origin w r m tyid d k (ek_rank k (ek_cells m rows)) NONE
Proof
  simp[ek_result_exact,ek_absent,MEM_MAP,EXISTS_PROD,ek_cells_mem]
QED

(* Reissuing an indistinguishable negative value at another root cannot
   replay the original proof citation. This applies to known false as well. *)
Theorem ek_receipt_pins_root:
  ek_run A t w tables grant k = EKAnswer p ev /\
  ek_run B t' w' tables' grant' k' = EKAnswer p' ev ==>
  grant = grant' /\ w = w' /\ t = t' /\ k = k' /\ p = p'
Proof
  strip_tac >> fs[ek_result_exact] >> gvs[] >>
  imp_res_tac (iffLR ek_origin_exact) >> gvs[]
QED

Definition ek_refines_def:
  ek_refines old new <=> set old SUBSET set new
End

Theorem ek_refines_exact:
  ek_good A old /\ ek_good A new ==>
  (ek_refines old new <=>
   !k b. ek_find old k = SOME b ==> ek_find new k = SOME b)
Proof
  strip_tac >>
  `(!k b. ek_find old k = SOME b <=> MEM (k,if b then 1 else 0) old) /\
   (!k b. ek_find new k = SOME b <=> MEM (k,if b then 1 else 0) new)`
     by metis_tac[ek_bit] >>
  simp[ek_refines_def,SUBSET_DEF,FORALL_PROD] >>
  eq_tac >- metis_tac[] >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `MEM (k,v) old` >>
  `v <= 1` by (fs[ek_good_def,EVERY_MEM,FORALL_PROD,so_value_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`k`,`v = 1`] mp_tac) >>
  Cases_on `v = 1` >> gvs[] >> `v = 0` by decide_tac >> gvs[]
QED

Theorem ek_refined_absence:
  ek_good A new /\ ek_find old k = NONE ==>
  (ek_find new k = NONE <=> !b. ~MEM (k,if b then 1 else 0) new)
Proof strip_tac >> Cases_on `ek_find new k` >> metis_tac[ek_bit,option_CLAUSES]
QED

(* The finite property scan consumes definite evidence. Arbitrarily many
   new consistent cells can settle additional cases without changing any
   previously determined existential or universal result. *)
Theorem ek_quantifier_refinement:
  ek_good A old /\ ek_good A new /\ ek_refines old new /\
  fqev_decide absorbing members (ek_find old) = SOME b ==>
  fqev_decide absorbing members (ek_find new) = SOME b
Proof metis_tac[ek_refines_exact,fqev_retained]
QED
