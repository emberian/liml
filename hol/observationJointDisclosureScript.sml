Theory observationJointDisclosure
Ancestors observationJointDialogue observationJointController list rich_list option pair arithmetic pred_set

(* A public key commits its whole private block to a single receiving row.
   Physical destination rows may accept overlapping sets of source rows,
   especially when their warrants differ. The following criterion uses
   the actual admission relation, which may include a cyclic continuation. *)
Definition ojg_budget_def:
  ojg_budget n src dst good <=>
    ?pin pick. !i. MEM i src ==> pin i < n /\ MEM (pick (pin i)) dst /\ good i (pick (pin i))
End

Definition ojg_cover_def:
  ojg_cover src dst good batch <=>
    EVERY (λj. MEM j dst) batch /\
    !i. MEM i src ==> EXISTS (good i) batch
End

(* An explicit encoder for any supplied cover. Its value is a public key,
   a slot in the disclosed batch, not the physical target ordinal itself. *)
Definition ojg_first_def:
  ojg_first p [] = NONE /\
  ojg_first p (x::xs) = (if p x then SOME 0 else OPTION_MAP SUC (ojg_first p xs))
End

Theorem ojg_first_some:
  !xs. IS_SOME (ojg_first p xs) <=> EXISTS p xs
Proof Induct >> simp[ojg_first_def] >> rw[] >> Cases_on `ojg_first p xs` >> gvs[]
QED

Theorem ojg_first_lands:
  !xs k. ojg_first p xs = SOME k ==> k < LENGTH xs /\ p (EL k xs)
Proof
  Induct >> simp[ojg_first_def] >> rpt gen_tac >> Cases_on `p h` >> simp[] >>
  Cases_on `ojg_first p xs` >> simp[] >> strip_tac >> gvs[]
QED

(* Minimizing the number of distinct public keys gives precisely the
   finite set-cover problem on the acceptance neighborhoods. No unique
   best partition or identification of individual sources is required. *)
Theorem ojg_information_budget:
  ojg_budget n src dst good <=>
    ?batch. LENGTH batch <= n /\ ojg_cover src dst good batch
Proof
  rw[ojg_budget_def] >> eq_tac >> strip_tac
  >- (qexists_tac `FILTER (λj. MEM j dst) (GENLIST pick n)` >>
      conj_tac >- metis_tac[LENGTH_FILTER_LEQ,LENGTH_GENLIST] >>
      simp[ojg_cover_def,EVERY_MEM,EXISTS_MEM,MEM_FILTER,MEM_GENLIST] >> metis_tac[]) >>
  map_every qexists_tac [`λi. THE (ojg_first (good i) batch)`,`λk. EL k batch`] >>
  rpt strip_tac >>
  `IS_SOME (ojg_first (good i) batch)` by metis_tac[ojg_cover_def,ojg_first_some] >>
  Cases_on `ojg_first (good i) batch` >> gvs[] >> drule ojg_first_lands >>
  fs[ojg_cover_def,EVERY_EL] >> metis_tac[LESS_LESS_EQ_TRANS]
QED

Definition ojg_keyed_def:
  ojg_keyed src dst good pin <=>
    ?pick. !i. MEM i src ==> MEM (pick (pin i)) dst /\ good i (pick (pin i))
End

Definition ojg_coarser_def:
  ojg_coarser src coarse fine <=>
    !i j. MEM i src /\ MEM j src /\ fine i = fine j ==> coarse i = coarse j
End

(* On three origins, row j pays precisely the origins other than j.
   Every pair of origins shares a row, the triple does not. Two distinct
   two-key disclosures both carry all warrants; no disclosure coarser
   than both can carry them. *)
Definition ojg_three_def: ojg_three = [0n;1;2]
End

Theorem ojg_two_cost:
  ojg_budget 2 ojg_three ojg_three ($<>) /\ ~ojg_budget 1 ojg_three ojg_three ($<>)
Proof
  conj_tac >- (
    simp[ojg_budget_def,ojg_three_def] >>
    map_every qexists_tac [`λi:num. if i=0 then 1n else 0`,`λk:num. k`] >> rw[] >> gvs[]) >>
  simp[ojg_budget_def,ojg_three_def] >> rpt gen_tac >>
  Cases_on `pick 0 = 0` >- (qexists_tac `0` >> simp[]) >>
  Cases_on `pick 0 = 1` >- (qexists_tac `1` >> simp[]) >>
  Cases_on `pick 0 = 2` >- (qexists_tac `2` >> simp[]) >>
  qexists_tac `0` >> simp[]
QED

Theorem ojg_incomparable_disclosures:
  ojg_keyed ojg_three ojg_three ($<>) (λi. i = 0) /\
  ojg_keyed ojg_three ojg_three ($<>) (λi. i = 2) /\
  !coarse:num -> 'a.
    ojg_coarser ojg_three coarse (λi. i = 0) /\
    ojg_coarser ojg_three coarse (λi. i = 2) ==>
    ~ojg_keyed ojg_three ojg_three ($<>) coarse
Proof
  rpt conj_tac
  >- (simp[ojg_keyed_def,ojg_three_def] >> qexists_tac `λb. if b then 1n else 0` >>
      rw[] >> gvs[])
  >- (simp[ojg_keyed_def,ojg_three_def] >> qexists_tac `λb. if b then 0n else 2` >>
      rw[] >> gvs[]) >>
  rpt strip_tac >>
  `coarse 0 = coarse 1 /\ coarse 1 = coarse 2` by (
    fs[ojg_coarser_def,ojg_three_def] >>
    metis_tac[DECIDE ``0n <> 2 /\ 1n <> 2 /\ 0n <> 1``]) >>
  fs[ojg_keyed_def,ojg_three_def] >> metis_tac[]
QED

(* Connect the disclosure budget to the exact physical landing relation at
   a saved journal. The caller supplies only a posterior of possible
   origins. The cut never assigns a landing to an unreachable public key. *)
Definition ojg_at_def:
  ojg_at n menu read finish see close allow tape i j <=>
    ojd_replays menu (see j) [] tape /\ allow i j /\
    ojd_same n menu (read i) (finish i) (see j) (close j) tape
End

Theorem ojg_landing_block:
  origins <> [] ==>
  (MEM j (ojd_lands n menu read finish see close allow origins dst tape) <=>
   MEM j dst /\ !i. MEM i origins ==> ojg_at n menu read finish see close allow tape i j)
Proof
  Cases_on `origins` >> simp[ojd_lands_def,MEM_FILTER,EVERY_MEM,ojg_at_def] >> metis_tac[]
QED

Triviality ojg_some_member:
  xs <> [] <=> ?x. MEM x xs
Proof Cases_on `xs` >> simp[] >> metis_tac[]
QED

Theorem ojg_key_blocks:
  ojg_keyed src dst good pin <=>
  !i. MEM i src ==> ?j. MEM j dst /\ !k. MEM k src /\ pin k = pin i ==> good k j
Proof
  rewrite_tac[ojg_keyed_def] >> eq_tac >- metis_tac[] >>
  strip_tac >> qexists_tac `λkey. @j. MEM j dst /\ !k. MEM k src /\ pin k = key ==> good k j` >>
  qx_gen_tac `i` >> strip_tac >>
  first_x_assum (qspec_then `i` mp_tac) >> simp[] >>
  PURE_ONCE_REWRITE_TAC[GSYM SELECT_THM] >> BETA_TAC >> metis_tac[]
QED

Theorem ojg_keyed_physical_landing:
  ojg_keyed src dst (ojg_at n menu read finish see close allow tape) pin <=>
   !i. MEM i src ==> ojd_lands n menu read finish see close allow
              (FILTER (λk. pin k = pin i) src) dst tape <> []
Proof
  simp[ojg_key_blocks,ojg_some_member,ojd_lands_def,MEM_FILTER,EVERY_MEM,ojg_at_def] >>
  metis_tac[]
QED
