Theory generativePortGrowthComposition
Ancestors generativePortGrowthOrigin generativePortGrowth chartSafetyArena list

(* Carry every retained address through two successive independent chart
   embeddings. The intermediate clock cancels out of the restriction. *)
Definition gpg_chain_def:
  gpg_chain (i:num list) (j:num list) = MAP (cg_nth 0 j) i
End

Theorem gpg_chain_lookup:
  a < LENGTH i /\ EL a i < LENGTH j ==>
  EL a (gpg_chain i j) = EL (EL a i) j
Proof simp[gpg_chain_def,EL_MAP,cg_nth_el]
QED

Theorem gpg_chain_valid:
  gpg_valid h i p q /\ gpg_valid other j q r ==>
  gpg_valid h (gpg_chain i j) p r
Proof
  PURE_REWRITE_TAC[gpg_valid_exact] >> strip_tac >>
  `LENGTH (gpg_chain i j) = LENGTH i` by simp[gpg_chain_def] >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  metis_tac[gpg_chain_lookup,sortingTheory.PERM_MEM_EQ,listTheory.MEM_EL,rich_listTheory.MEM_COUNT_LIST]
QED

Theorem gpg_chain_packed:
  gpg_valid h i p q /\ gpg_valid other j q r /\ a < LENGTH i ==>
  gpg_embed j r (gpg_embed i q (k * LENGTH i + a)) =
    gpg_embed (gpg_chain i j) r (k * LENGTH i + a)
Proof
  PURE_REWRITE_TAC[gpg_valid_exact] >> strip_tac >>
  `a < LENGTH p /\ EL a i < LENGTH j /\ EL a i < LENGTH q` by metis_tac[] >>
  `LENGTH (gpg_chain i j) = LENGTH i` by simp[gpg_chain_def] >>
  ASM_SIMP_TAC std_ss [gpg_embed_def,gpg_map_packed,cg_nth_el,gpg_chain_lookup]
QED

Theorem gpg_chain_ticket:
  gpg_valid h i p q /\ gpg_valid other j q r ==>
  gpg_embed j r (gpg_embed i q t) = gpg_embed (gpg_chain i j) r t
Proof
  strip_tac >> `0 < LENGTH i` by fs[gpg_valid_def] >>
  metis_tac[gpg_chain_packed,arithmeticTheory.DIVISION]
QED

(* Partial provenance composes too. NONE at either stage is exactly
   the absence of a common ancestor in the original address family. *)
Theorem gpg_chain_origin:
  gpg_valid h i p q /\ gpg_valid other j q r ==>
  gpg_origin (gpg_chain i j) r t =
    OPTION_BIND (gpg_origin j r t) (gpg_origin i q)
Proof
  strip_tac >>
  `gpg_valid h (gpg_chain i j) p r` by metis_tac[gpg_chain_valid] >>
  `∀z. gpg_origin (gpg_chain i j) r t = SOME z ⇔ gpg_embed (gpg_chain i j) r z = t`
    by metis_tac[gpg_origin_exact] >>
  `∀x. gpg_origin j r t = SOME x ⇔ gpg_embed j r x = t` by metis_tac[gpg_origin_exact] >>
  `∀x z. gpg_origin i q x = SOME z ⇔ gpg_embed i q z = x` by metis_tac[gpg_origin_exact] >>
  `∀z. gpg_embed (gpg_chain i j) r z = gpg_embed j r (gpg_embed i q z)` by metis_tac[gpg_chain_ticket] >>
  `∀z. (gpg_origin (gpg_chain i j) r t = SOME z ⇔
        OPTION_BIND (gpg_origin j r t) (gpg_origin i q) = SOME z)`
    by ASM_SIMP_TAC (srw_ss()) [] >>
  metis_tac[optionTheory.option_CASES,optionTheory.NOT_SOME_NONE]
QED
