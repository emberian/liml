Theory holeFutureUniformTransport
Ancestors
  holeFutureUniform holeFutureCuts holeDonation holeProtocol list pred_set
  arithmetic pair

(* Cache the packed descriptor of every leaf that the certificate actually
   checks. Unselected siblings of a proven comparison contribute nothing.
   A conservative unpruned branch remains in this finite list even if no
   valuation reaches it. *)
Definition hfu_leaves_def:
  hfu_leaves choices i pins (HPLeaf h ds) =
    [hp_pack (hfu_descriptor pins h ds)] /\
  hfu_leaves choices i pins (HPTest a b yes no) =
    (if MEM (2*i+1) choices then [] else
       hfu_leaves choices (2*i) (hfu_learn pins a b) yes) ++
    (if MEM (2*i) choices then [] else
       hfu_leaves choices (2*i+1) pins no)
End

(* Once the tree has checked, neither the arithmetic branch decisions nor
   its fixing of each leaf's numerical coordinates depends on the cut.
   Changing the recipient changes exactly the remaining evidence lists. *)
Theorem hfu_tree_recut:
  !t i pins guards. hfu_tree base goal choices i pins guards t ==>
    (hfu_tree now target choices i pins guards t <=>
     EVERY (λd. hd_residue now d = target) (hfu_leaves choices i pins t))
Proof
  Induct >> simp[hfu_tree_def,hfu_leaves_def,hfu_leaf_def] >>
  rpt gen_tac >> Cases_on `MEM (2*i+1) choices` >>
  Cases_on `MEM (2*i) choices` >> simp[] >> metis_tac[]
QED

Theorem hfu_tree_grow:
  !t i pins guards. hfu_tree base goal choices i pins guards t ==>
    hfu_tree (gift ++ base) (hd_residue gift goal) choices i pins guards t
Proof
  rpt strip_tac >>
  `!newcut target. hfu_tree newcut target choices i pins guards t <=>
   EVERY (λd. hd_residue newcut d = target) (hfu_leaves choices i pins t)`
    by metis_tac[hfu_tree_recut] >>
  `EVERY (λd. hd_residue base d = goal) (hfu_leaves choices i pins t)`
    by metis_tac[] >>
  simp[EVERY_MEM,hd_residue_compose] >> fs[EVERY_MEM]
QED

(* Seed and supplied branch selectors are bit-for-bit identical. In
   particular no new invocation of the hole classifier is required. *)
Theorem hfu_check_grow:
  hfu_check arity G env p slots base cert ==>
  hfu_check arity G env p slots (gift ++ base) cert
Proof
  simp[hfu_check_def,LET_THM,hd_residue_compose] >> metis_tac[hfu_tree_grow]
QED

Theorem hfu_check_recut:
  hfu_check arity G env p slots base cert ==>
   (hfu_check arity G env p slots now cert <=>
    let t = hp_compile G env p slots;
        goal = hd_residue now (hp_pack (hp_run (rq_env (TAKE arity cert)) t)) in
      EVERY (λd. hd_residue now d = goal)
        (hfu_leaves (DROP arity cert) 1 [] t))
Proof
  simp[hfu_check_def,LET_THM] >> metis_tac[hfu_tree_recut]
QED

Triviality hfu_tree_extensional:
  set base = set now ==>
   !t i pins guards. hfu_tree base goal choices i pins guards t =
                     hfu_tree now goal choices i pins guards t
Proof
  strip_tac >> Induct >> simp[hfu_tree_def,hfu_leaf_def] >>
  metis_tac[hd_residue_extensional]
QED

Theorem hfu_check_extensional:
  set base = set now ==>
   (hfu_check arity G env p slots base cert <=> hfu_check arity G env p slots now cert)
Proof
  simp[hfu_check_def,LET_THM] >> metis_tac[hfu_tree_extensional,hd_residue_extensional]
QED

Theorem hfu_check_larger:
  set base SUBSET set now /\ hfu_check arity G env p slots base cert ==>
  hfu_check arity G env p slots now cert
Proof
  strip_tac >> `set (now ++ base) = set now` by (simp[] >> fs[SUBSET_DEF,EXTENSION] >> metis_tac[]) >>
  metis_tac[hfu_check_grow,hfu_check_extensional]
QED
