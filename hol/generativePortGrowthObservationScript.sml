Theory generativePortGrowthObservation
Ancestors generativePortGrowth chartSafetyArena list rich_list indexedLists arithmetic

(* A lift is already known to land the old action in the old image.
   Bijection forces it to preserve the complementary fresh addresses. *)
Theorem gpg_image_invariant:
  gpg_valid h inj old big /\ a < LENGTH big ==>
  (MEM (EL a big) inj <=> MEM a inj)
Proof
  strip_tac >>
  `cg_perm_ok (LENGTH old) (LENGTH old) old /\ cg_perm_ok (LENGTH big) (LENGTH big) big`
    by fs[gpg_valid_def] >>
  drule (gpg_valid_exact |> EQ_IMP_RULE |> fst) >> strip_tac >>
  `∀z. MEM z inj ⇔ ∃j. j < LENGTH old /\ EL j inj = z` by metis_tac[MEM_EL] >>
  `∀j. j < LENGTH old ==> EL j old < LENGTH old /\ ∃k. k < LENGTH old /\ EL k old = j`
    by metis_tac[cg_perm_exact] >>
  `∀x y. x < LENGTH big /\ y < LENGTH big /\ EL x big = EL y big ==> x = y`
    by metis_tac[cg_perm_exact] >>
  eq_tac >> strip_tac
  >- (qpat_x_assum `∀z. MEM z inj ⇔ _` (fn th =>
        assume_tac (Q.SPEC `a` th) >> mp_tac (Q.SPEC `EL a big` th)) >>
      asm_rewrite_tac[] >> disch_then (qx_choose_then `j` strip_assume_tac) >>
      `∃k. k < LENGTH old /\ EL k old = j` by metis_tac[] >>
      `EL (EL k inj) big = EL a big /\ EL k inj < LENGTH big` by metis_tac[] >>
      metis_tac[]) >>
  metis_tac[]
QED

Theorem gpg_same_old:
  gpg_valid h inj old big /\ gpg_valid h inj old other /\ MEM a inj ==>
  EL a other = EL a big
Proof
  PURE_REWRITE_TAC[gpg_valid_exact] >> strip_tac >>
  `∃j. j < LENGTH old /\ EL j inj = a` by metis_tac[MEM_EL] >> metis_tac[]
QED

Definition gpg_swap_def:
  gpg_swap x y (v:num) = if v = x then y else if v = y then x else v
End
Theorem gpg_swap_twice[simp]:
  gpg_swap x y (gpg_swap x y v) = v
Proof rw[gpg_swap_def]
QED
Theorem gpg_swap_inj[simp]:
  (gpg_swap x y a = gpg_swap x y b) <=> a = b
Proof rw[gpg_swap_def]
QED
Triviality gpg_swap_bound:
  x < n /\ y < n /\ a < n ==> gpg_swap x y a < n
Proof rw[gpg_swap_def]
QED

(* Postcompose an admitted lift by exchanging any two fresh destinations. *)
Definition gpg_exchange_def:
  gpg_exchange x y big = MAP (gpg_swap x y) big
End

Theorem gpg_exchange_perm:
  cg_perm_ok (LENGTH big) (LENGTH big) big /\ x < LENGTH big /\ y < LENGTH big ==>
  cg_perm_ok (LENGTH big) (LENGTH big) (gpg_exchange x y big)
Proof
  PURE_REWRITE_TAC[cg_perm_exact] >> simp[gpg_exchange_def,EL_MAP] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> irule gpg_swap_bound >> simp[]) >>
  rpt strip_tac >>
  `gpg_swap x y b < LENGTH big` by simp[gpg_swap_bound] >>
  qpat_x_assum `∀b. b < LENGTH big ⇒ ∃a. _`
    (qspec_then `gpg_swap x y b` mp_tac) >> simp[] >>
  disch_then (qx_choose_then `i` strip_assume_tac) >> qexists_tac `i` >> simp[EL_MAP]
QED

Theorem gpg_exchange_lift:
  gpg_valid h inj old big /\ x < LENGTH big /\ y < LENGTH big /\ ~MEM x inj /\ ~MEM y inj ==>
  gpg_valid h inj old (gpg_exchange x y big)
Proof
  strip_tac >> drule (gpg_valid_exact |> EQ_IMP_RULE |> fst) >> strip_tac >>
  `cg_perm_ok (LENGTH big) (LENGTH big) big` by fs[gpg_valid_def] >>
  `cg_perm_ok (LENGTH big) (LENGTH big) (gpg_exchange x y big)` by metis_tac[gpg_exchange_perm] >>
  `PERM (gpg_exchange x y big) (COUNT_LIST (LENGTH big))` by fs[cg_perm_list] >>
  `LENGTH (gpg_exchange x y big) = LENGTH big` by simp[gpg_exchange_def] >>
  rewrite_tac[gpg_valid_exact] >> asm_rewrite_tac[] >> rpt strip_tac >>
  `EL x' inj < LENGTH big /\ EL x' old < LENGTH inj` by metis_tac[gpg_row,gpg_valid_def] >>
  `MEM (EL (EL x' old) inj) inj` by metis_tac[MEM_EL] >>
  simp[gpg_exchange_def,EL_MAP,gpg_swap_def] >> metis_tac[]
QED

Definition gpg_invariant_def:
  gpg_invariant (P:num -> 'a) big <=> !a. a < LENGTH big ==> P (EL a big) = P a
End

(* A table comparing observations has to respect every compatible grown
   clock. One certified clock and agreement across the entire fresh
   complement are both necessary and sufficient. *)
Theorem gpg_all_lifts:
  gpg_valid h inj old big ==>
  ((!q. LENGTH q = LENGTH big /\ gpg_valid h inj old q ==> gpg_invariant P q) <=>
   gpg_invariant P big /\
   (!x y. x < LENGTH big /\ y < LENGTH big /\ ~MEM x inj /\ ~MEM y inj ==> P x = P y))
Proof
  strip_tac >> eq_tac
  >- (strip_tac >> conj_tac >- metis_tac[] >> rpt strip_tac >>
      `gpg_valid h inj old (gpg_exchange x y big)` by metis_tac[gpg_exchange_lift] >>
      `LENGTH (gpg_exchange x y big) = LENGTH big` by simp[gpg_exchange_def] >>
      `gpg_invariant P big /\ gpg_invariant P (gpg_exchange x y big)` by metis_tac[] >>
      `cg_perm_ok (LENGTH big) (LENGTH big) big` by fs[gpg_valid_def] >>
      `∃j. j < LENGTH big /\ EL j big = x` by metis_tac[cg_perm_exact] >>
      `EL j (gpg_exchange x y big) = y` by simp[gpg_exchange_def,EL_MAP,gpg_swap_def] >>
      metis_tac[gpg_invariant_def]) >>
  simp[gpg_invariant_def] >> rpt strip_tac >> Cases_on `MEM a inj`
  >- metis_tac[gpg_same_old] >>
  `~MEM (EL a q) inj /\ ~MEM (EL a big) inj` by metis_tac[gpg_image_invariant] >>
  `EL a q < LENGTH big /\ EL a big < LENGTH big` by metis_tac[gpg_valid_def,gpg_row] >>
  metis_tac[]
QED
