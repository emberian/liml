Theory scopedFamilyComposition
Ancestors scopedReplyFamily list option pair pred_set

(* A case slot remembers provenance even when two slots demand the same
   ground. Cut admission observes the presence of grounds. *)
Definition sfc_facts_def:
  sfc_facts slots = set (MAP SND slots)
End

Definition sfc_ready_def:
  sfc_ready env fs cases <=>
    ?slots. sf_require env cases = SOME slots /\ sf_holes fs slots = []
End

(* Compare arbitrary lexical environments. The same membership journal is
   offered to both sides, so the comparison isolates the case programs. *)
Definition sfc_entails_def:
  sfc_entails envA asrc envB bdst <=>
    !fs. sfc_ready envB fs bdst ==> sfc_ready envA fs asrc
End

Definition sfc_strengthens_def:
  sfc_strengthens asrc bdst <=> !env. sfc_entails env asrc env bdst
End

Theorem sfc_holes_set:
  set (sf_holes fs slots) = sfc_facts slots DIFF set fs
Proof simp[EXTENSION,sfc_facts_def,sf_holes_mem]
QED

Theorem sfc_ready_exact:
  sfc_ready env fs cases <=>
    ?slots. sf_require env cases = SOME slots /\ sfc_facts slots SUBSET set fs
Proof
  simp[sfc_ready_def,sf_holes_empty,sfc_facts_def,SUBSET_DEF]
QED

Theorem sfc_admissible_iff:
  (?fs. sfc_ready env fs cases) <=> IS_SOME (sf_require env cases)
Proof
  Cases_on `sf_require env cases` >> simp[sfc_ready_exact] >>
  qexists_tac `MAP SND x` >> simp[sfc_facts_def]
QED

(* If the receiving edition has a defined demand, its smallest admissible
   journal tests the entire implication. An undefined source fails there. *)
Theorem sfc_entails_exact:
  sfc_entails envA asrc envB bdst <=>
    !bs. sf_require envB bdst = SOME bs ==>
      ?aslots. sf_require envA asrc = SOME aslots /\
               sfc_facts aslots SUBSET sfc_facts bs
Proof
  simp_tac bool_ss [sfc_entails_def,sfc_ready_exact] >>
  eq_tac >> strip_tac
  >- (gen_tac >> strip_tac >>
      first_x_assum (qspec_then `MAP SND bs` mp_tac) >>
      simp[sfc_facts_def] >> metis_tac[]) >>
  metis_tac[SUBSET_TRANS]
QED

Theorem sfc_separating_cut:
  ~sfc_entails envA asrc envB bdst <=>
    ?bs. sf_require envB bdst = SOME bs /\
         sfc_ready envB (MAP SND bs) bdst /\
         ~sfc_ready envA (MAP SND bs) asrc
Proof
  simp[sfc_entails_exact,sfc_ready_exact,sfc_facts_def] >> metis_tac[SUBSET_REFL]
QED

Theorem sfc_admissible_strengthening:
  IS_SOME (sf_require envB bdst) /\ sfc_entails envA asrc envB bdst <=>
  ?a b. sf_require envA asrc = SOME a /\ sf_require envB bdst = SOME b /\
        sfc_facts a SUBSET sfc_facts b
Proof Cases_on `sf_require envB bdst` >> simp[sfc_entails_exact]
QED

Theorem sfc_entails_trans:
  sfc_entails envA a envB b /\ sfc_entails envB b envC c ==>
  sfc_entails envA a envC c
Proof simp[sfc_entails_def] >> metis_tac[]
QED

Theorem sfc_strengthens_preorder:
  (!a. sfc_strengthens a a) /\
  (!a b c. sfc_strengthens a b /\ sfc_strengthens b c ==> sfc_strengthens a c)
Proof simp[sfc_strengthens_def,sfc_entails_def] >> metis_tac[]
QED

Theorem sfc_same_admissions:
  (!fs. sfc_ready envA fs a <=> sfc_ready envB fs b) <=>
  (sf_require envA a = NONE /\ sf_require envB b = NONE) \/
  (?aslots bs. sf_require envA a = SOME aslots /\ sf_require envB b = SOME bs /\
               sfc_facts aslots = sfc_facts bs)
Proof
  `(!fs. sfc_ready envA fs a <=> sfc_ready envB fs b) <=>
      sfc_entails envA a envB b /\ sfc_entails envB b envA a`
    by (simp[sfc_entails_def] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  Cases_on `sf_require envA a` >> Cases_on `sf_require envB b` >>
  simp[sfc_entails_exact] >> metis_tac[SUBSET_ANTISYM,SUBSET_REFL]
QED

(* Across a recut, some previously available grounds may have been revoked.
   The three contributions are disjoint: old holes still unpaid, evidence
   previously present but absent now, and new requirements unmet now. *)
Theorem sfc_recut_obligations:
  sfc_entails envA a envB b /\
  sf_require envA a = SOME aslots /\ sf_require envB b = SOME bs ==>
  set (sf_holes now bs) =
     (set (sf_holes prior aslots) DIFF set now) UNION
     ((sfc_facts aslots INTER set prior) DIFF set now) UNION
     ((sfc_facts bs DIFF sfc_facts aslots) DIFF set now)
Proof
  simp[sfc_entails_exact,sfc_holes_set] >> rw[] >> fs[] >>
  fs[EXTENSION,SUBSET_DEF] >> metis_tac[]
QED

Theorem sfc_three_edition_obligations:
  sfc_entails envA a envB b /\ sfc_entails envB b envC c /\
  sf_require envA a = SOME aslots /\ sf_require envB b = SOME bs /\
  sf_require envC c = SOME cs ==>
  set (sf_holes fs cs) =
    set (sf_holes fs aslots) UNION
    ((sfc_facts bs DIFF sfc_facts aslots) DIFF set fs) UNION
    ((sfc_facts cs DIFF sfc_facts bs) DIFF set fs)
Proof
  simp[sfc_entails_exact,sfc_holes_set] >> rw[] >> fs[] >>
  fs[EXTENSION,SUBSET_DEF] >> metis_tac[]
QED

Theorem sfc_ready_append:
  sfc_ready env fs (xs ++ ys) <=> sfc_ready env fs xs /\ sfc_ready env fs ys
Proof
  Cases_on `sf_require env xs` >> Cases_on `sf_require env ys` >>
  simp[sfc_ready_exact,sf_require_append,sfc_facts_def]
QED

Theorem sfc_ready_cases:
  !cs. sfc_ready env fs cs <=> EVERY (\c. sfc_ready env fs [c]) cs
Proof
  Induct >- simp[sfc_ready_exact,sf_require_def,sf_require_with_def,sfc_facts_def] >>
  gen_tac >> simp[] >> `h::cs = [h] ++ cs` by simp[] >> metis_tac[sfc_ready_append]
QED

Theorem sfc_case_reordering:
  set xs = set ys ==> (!env fs. sfc_ready env fs xs <=> sfc_ready env fs ys)
Proof PURE_ONCE_REWRITE_TAC[sfc_ready_cases] >> simp[EVERY_MEM,EXTENSION] >> metis_tac[]
QED

Theorem sfc_strengthen_components:
  sfc_entails envA a envB b /\ sfc_entails envA c envB d ==>
  sfc_entails envA (a ++ c) envB (b ++ d)
Proof simp[sfc_entails_def,sfc_ready_append] >> metis_tac[]
QED

(* The paid-status observation includes boundary validation, carrier
   checking and lexical availability. A target that faults on this journal
   supplies no admissible cut. *)
Theorem sfc_paid_at_cut:
  sf_gate fs edition req row j = SFPaid slots <=>
  sf_gate (MAP SND slots) edition req row j = SFPaid slots /\
  sfc_facts slots SUBSET set fs
Proof Cases_on `edition` >> simp[sf_gate_paid_iff,sfc_facts_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem sfc_paid_simulation_iff:
  (!fs bs. sf_gate fs target q2 r2 j2 = SFPaid bs ==>
      ?aslots. sf_gate fs source q1 r1 j1 = SFPaid aslots) <=>
  (!bs. sf_gate (MAP SND bs) target q2 r2 j2 = SFPaid bs ==>
      ?aslots. sf_gate (MAP SND aslots) source q1 r1 j1 = SFPaid aslots /\
               sfc_facts aslots SUBSET sfc_facts bs)
Proof
  eq_tac >> strip_tac
  >- (rpt strip_tac >>
      first_x_assum (qspecl_then [`MAP SND bs`,`bs`] mp_tac) >>
      asm_rewrite_tac[] >> disch_then (qx_choose_then `ss` mp_tac) >>
      PURE_ONCE_REWRITE_TAC[sfc_paid_at_cut] >> simp[sfc_facts_def] >>
      metis_tac[SUBSET_REFL]) >>
  rpt strip_tac >>
  qpat_x_assum `sf_gate fs target _ _ _ = _`
    (strip_assume_tac o ONCE_REWRITE_RULE[sfc_paid_at_cut]) >>
  first_x_assum (qspec_then `bs` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `ss` strip_assume_tac) >> qexists_tac `ss` >>
  PURE_ONCE_REWRITE_TAC[sfc_paid_at_cut] >> metis_tac[SUBSET_TRANS]
QED

(* A statically well-formed edition can still address a missing row. Even
   the full set of grounds cannot repair this lexical fault. *)
Theorem sfc_unavailable_is_vacuous:
  let broken = [SFCase 5 (SFBool T) (SFJournal 0 0) (SFLit 0) (SFLit 0)] in
    sf_wf (SFEdition SONat 0 broken) /\
    (!row. sf_require [row] broken = NONE) /\
    (!row cases. sfc_entails [row] cases [row] broken) /\
    (!row. ~sfc_entails [row] broken [row] [])
Proof
  simp[sfc_entails_exact,sf_wf_def,sf_case_wf_def,sf_type_def,
       sf_require_def,sf_require_with_def,sf_one_def,sf_eval_def,sf_lower_def,
       residentSourceTheory.interpret_def,residentExprTheory.read_field_def,
       residentExprTheory.safe_index_def]
QED
