Theory generativePortGrowthOrigin
Ancestors generativePortGrowth chartSafetyArena list indexedLists arithmetic

Theorem gpg_reembed_packed:
  a < LENGTH big /\ MEM a inj ==>
  gpg_embed inj big (k * LENGTH inj + findi a inj) = k * LENGTH big + a
Proof
  strip_tac >>
  `findi a inj < LENGTH inj /\ EL (findi a inj) inj = a` by metis_tac[MEM_findi,EL_findi] >>
  ASM_SIMP_TAC std_ss[gpg_embed_def,gpg_map_packed,cg_nth_el]
QED

Theorem gpg_origin_recovers_packed:
  a < LENGTH big /\ gpg_origin inj big (k * LENGTH big + a) = SOME t ==>
  gpg_embed inj big t = k * LENGTH big + a
Proof
  strip_tac >> Cases_on `MEM a inj`
  >- metis_tac[gpg_origin_packed,gpg_reembed_packed,optionTheory.SOME_11] >>
  `0 < LENGTH big` by decide_tac >>
  `(k * LENGTH big + a) MOD LENGTH big = a` by simp[MOD_MULT] >>
  metis_tac[gpg_with_no_old_address,optionTheory.NOT_SOME_NONE]
QED

Theorem gpg_origin_exact:
  gpg_valid h inj old big ==>
  (gpg_origin inj big t = SOME original <=> gpg_embed inj big original = t)
Proof
  strip_tac >> `0 < LENGTH big` by fs[gpg_valid_def] >>
  metis_tac[gpg_surviving_origin,gpg_origin_recovers_packed,DIVISION]
QED

(* An arbitrary independent arrival retains its exact old provenance in
   the reverse old chart. A genuinely fresh arrival stays fresh after
   pulling back, even when the grown route has nontrivial fresh motion. *)
Theorem gpg_origin_return:
  gpg_valid h inj old big ==>
  gpg_origin inj big (gpg_pull big a) = OPTION_MAP (gpg_pull old) (gpg_origin inj big a)
Proof
  strip_tac >>
  `0 < LENGTH big /\ cg_perm_ok (LENGTH big) (LENGTH big) big` by fs[gpg_valid_def] >>
  Cases_on `gpg_origin inj big a` >> simp[]
  >- (Cases_on `gpg_origin inj big (gpg_pull big a)` >> simp[] >>
      metis_tac[gpg_origin_exact,gpg_roundtrip,gpg_restriction,optionTheory.NOT_SOME_NONE])
  >> metis_tac[gpg_origin_exact,gpg_inverse_restriction]
QED
