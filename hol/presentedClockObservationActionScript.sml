Theory presentedClockObservationAction
Ancestors presentedClockObservationLaws presentedClockObservation list pair option pred_set

(* The carrier consists only of classes which contain a represented
   occurrence. Repeated occurrences with the same class give one point. *)
Definition pca_carrier_def:
  pca_carrier ps R C ⇔ ∃x. MEM x ps ∧ C = R x
End

(* A named move has as its class all occurrences related to the image
   of any representative. The same formula describes arbitrary words. *)
Definition pca_move_def:
  pca_move ps R a C = (λy. ∃x. MEM x ps ∧ C = R x ∧ R (a x) y)
End

Theorem pca_move_word:
  pco_legal ns w ∧ MEM x ps ⇒
  pca_move ps (pco_related ps ns f g rs) (pco_word f g w) (pco_related ps ns f g rs x) =
  pco_related ps ns f g rs (pco_word f g w x)
Proof
  simp[FUN_EQ_THM,pca_move_def] >> rpt strip_tac >> eq_tac >>
  metis_tac[pco_stable,pco_equivalence,pco_class_eq]
QED

Theorem pca_named_move:
  MEM h ns ∧ MEM x ps ⇒
  pca_move ps (pco_related ps ns f g rs) (f h) (pco_related ps ns f g rs x) =
    pco_related ps ns f g rs (f h x) ∧
  pca_move ps (pco_related ps ns f g rs) (g h) (pco_related ps ns f g rs x) =
    pco_related ps ns f g rs (g h x)
Proof
  `∀b. pco_word f g [(b,h)] = (if b then f h else g h)`
    by (simp[FUN_EQ_THM,pco_word_def,pco_letter_def] >> rw[]) >>
  strip_tac >> conj_tac >-
    (mp_tac (Q.INST [`w` |-> `[(T,h)]`] pca_move_word) >> simp[pco_legal_def]) >>
  mp_tac (Q.INST [`w` |-> `[(F,h)]`] pca_move_word) >> simp[pco_legal_def]
QED

Definition pca_named_def:
  pca_named ps R act h = pca_move ps R (act h)
End

Theorem pca_word_class:
  pco_wf ps ns f g rs ⇒
  ∀w x. pco_legal ns w ∧ MEM x ps ⇒
    pco_word (pca_named ps (pco_related ps ns f g rs) f)
             (pca_named ps (pco_related ps ns f g rs) g) w (pco_related ps ns f g rs x) =
    pco_related ps ns f g rs (pco_word f g w x)
Proof
  strip_tac >> Induct >- simp[pco_word_def] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `h0` >>
  simp[pco_legal_def,pco_word_def,pco_letter_def] >>
  rpt strip_tac >> fs[GSYM pco_legal_def] >> simp[pca_named_def,pca_named_move] >>
  first_x_assum irule >> metis_tac[pco_wf_def]
QED

(* Target maps are required to preserve the roster and be inverses there.
   The relators act identically on each carrier point. No individual
   generator is required to act identically. *)
Definition pca_action_def:
  pca_action carrier ns pos neg rs ⇔
    (∀h x. MEM h ns ∧ carrier x ⇒
      carrier (pos h x) ∧ carrier (neg h x) ∧ neg h (pos h x) = x ∧ pos h (neg h x) = x) ∧
    (∀u v x. MEM (u,v) rs ∧ carrier x ⇒ pco_word pos neg u x = pco_word pos neg v x)
End

Triviality pca_generator_laws:
  pco_wf ps ns f g rs ∧ MEM h ns ∧ MEM x ps ⇒
  MEM (f h x) ps ∧ MEM (g h x) ps ∧ g h (f h x) = x ∧ f h (g h x) = x
Proof simp[pco_wf_def]
QED

Triviality pca_at_class:
  pco_wf ps ns f g rs ∧ MEM h ns ∧ MEM x ps ⇒
  let R = pco_related ps ns f g rs; P = pca_named ps R f; N = pca_named ps R g in
  pca_carrier ps R (P h (R x)) ∧ pca_carrier ps R (N h (R x)) ∧
  N h (P h (R x)) = R x ∧ P h (N h (R x)) = R x
Proof
  strip_tac >> drule_all pca_generator_laws >> strip_tac >>
  simp[LET_THM,pca_named_def,pca_named_move,pca_carrier_def] >> metis_tac[]
QED

Triviality pca_relator_at:
  pco_wf ps ns f g rs ∧ MEM (u,v) rs ∧ MEM x ps ⇒
  let R = pco_related ps ns f g rs; P = pca_named ps R f; N = pca_named ps R g in
  pco_word P N u (R x) = pco_word P N v (R x)
Proof
  strip_tac >> `pco_legal ns u ∧ pco_legal ns v` by metis_tac[pco_wf_def] >>
  simp[LET_THM,pca_word_class,pco_class_eq] >> metis_tac[pcl_relation]
QED

Theorem pca_quotient_action:
  pco_wf ps ns f g rs ⇒
  let R = pco_related ps ns f g rs in
    pca_action (pca_carrier ps R) ns (pca_named ps R f) (pca_named ps R g) rs
Proof
  simp[LET_THM,pca_action_def] >> strip_tac >> conj_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `pca_carrier _ _ _` (strip_assume_tac o REWRITE_RULE [pca_carrier_def]) >> gvs[]
  >- (irule (SIMP_RULE (srw_ss()) [LET_THM] pca_at_class) >> simp[])
  >> irule (SIMP_RULE (srw_ss()) [LET_THM] pca_relator_at) >> simp[]
QED

Definition pca_equivariant_def:
  pca_equivariant carrier ns pos neg pos' neg' obs ⇔
    ∀h x. MEM h ns ∧ carrier x ⇒
      obs (pos h x) = pos' h (obs x) ∧ obs (neg h x) = neg' h (obs x)
End

Definition pca_relators_def:
  pca_relators ps p n rs obs ⇔ ∀u v x. MEM (u,v) rs ∧ MEM x ps ⇒
    pco_word p n u (obs x) = pco_word p n v (obs x)
End

Theorem pca_word_equivariant:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ⇒
  ∀w x. pco_legal ns w ∧ MEM x ps ⇒ obs (pco_word f g w x) = pco_word p n w (obs x)
Proof
  strip_tac >> Induct >- simp[pco_word_def] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `h0` >>
  simp[pco_legal_def,pco_word_def,pco_letter_def] >>
  rpt strip_tac >> fs[GSYM pco_legal_def] >>
  drule_all pca_generator_laws >> strip_tac >> fs[pca_equivariant_def] >> simp[]
QED

Theorem pca_image_obeys:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ∧
  pca_relators ps p n rs obs ⇒ pcl_obeys ps ns f g rs obs
Proof
  strip_tac >>
  `∀w x. pco_legal ns w ∧ MEM x ps ⇒ obs (pco_word f g w x) = pco_word p n w (obs x)`
    by metis_tac[pca_word_equivariant] >>
  `∀w x. pco_legal ns w ∧ MEM x ps ⇒ MEM (pco_word f g w x) ps`
    by metis_tac[pco_word_member] >>
  rw[pcl_obeys_def,pcl_head_def,pco_word_append] >> simp[] >>
  fs[pca_relators_def] >> AP_TERM_TAC >> metis_tac[]
QED

Definition pca_factor_def:
  pca_factor ps R ns f g p n obs k ⇔
    (∀x. MEM x ps ⇒ k (R x) = obs x) ∧
    pca_equivariant (pca_carrier ps R) ns (pca_named ps R f) (pca_named ps R g) p n k
End

Triviality pca_factors_equivariantly:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ∧
  (∀x. MEM x ps ⇒ k (pco_related ps ns f g rs x) = obs x) ⇒
  pca_factor ps (pco_related ps ns f g rs) ns f g p n obs k
Proof
  simp[pca_factor_def,pca_equivariant_def,pca_carrier_def,pca_named_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[pca_named_move,pco_wf_def]
QED

Theorem pca_unique:
  pca_factor ps R ns f g p n obs k ∧ pca_factor ps R ns f g p n obs l ∧ pca_carrier ps R C ⇒ k C = l C
Proof simp[pca_factor_def,pca_carrier_def] >> metis_tac[]
QED

Triviality pca_factor_relators:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ∧
  pca_factor ps (pco_related ps ns f g rs) ns f g p n obs k ⇒
  pca_relators ps p n rs obs
Proof
  strip_tac >>
  `∀x. MEM x ps ⇒ k (pco_related ps ns f g rs x) = obs x` by fs[pca_factor_def] >>
  `∀w x. pco_legal ns w ∧ MEM x ps ⇒ obs (pco_word f g w x) = pco_word p n w (obs x)`
    by metis_tac[pca_word_equivariant] >>
  rw[pca_relators_def] >>
  `pco_legal ns u ∧ pco_legal ns v` by metis_tac[pco_wf_def] >>
  `MEM (pco_word f g u x) ps ∧ MEM (pco_word f g v x) ps` by metis_tac[pco_word_member] >>
  `pco_related ps ns f g rs (pco_word f g u x) = pco_related ps ns f g rs (pco_word f g v x)`
    by (simp[pco_class_eq] >> metis_tac[pcl_relation]) >>
  metis_tac[]
QED

(* Given a generator-commuting observation of the original occurrences,
   the target needs to satisfy the relators only on its observed image.
   Exactly then it factors, uniquely on the represented quotient, through
   a map commuting with both directions of every named generator. *)
Theorem pca_equivariant_reflection:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ⇒
  (pca_relators ps p n rs obs ⇔
    ∃k. pca_factor ps (pco_related ps ns f g rs) ns f g p n obs k ∧
        ∀l C. pca_factor ps (pco_related ps ns f g rs) ns f g p n obs l ∧
              pca_carrier ps (pco_related ps ns f g rs) C ⇒ l C = k C)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `pcl_obeys ps ns f g rs obs` by metis_tac[pca_image_obeys] >>
      `∃k. ∀x. MEM x ps ⇒ k (pco_related ps ns f g rs x) = obs x`
        by metis_tac[pcl_factor] >> pop_assum strip_assume_tac >> qexists_tac `k` >>
      `pca_factor ps (pco_related ps ns f g rs) ns f g p n obs k`
        by metis_tac[pca_factors_equivariantly] >>
      simp[] >> metis_tac[pca_unique]) >>
  strip_tac >> metis_tac[pca_factor_relators]
QED

(* When the named generators already obey a relator on the observed image,
   the target still inherits all inverse laws on that image. No assumption
   about points outside the image occurs in this statement. *)
Theorem pca_image_action:
  pco_wf ps ns f g rs ∧ pca_equivariant (λx. MEM x ps) ns f g p n obs ∧
  pca_relators ps p n rs obs ⇒ pca_action (pca_carrier ps obs) ns p n rs
Proof
  simp[pca_action_def,pca_equivariant_def,pca_relators_def,pca_carrier_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[pca_generator_laws]
QED

(* The carrier is finite regardless of the ambient occurrence type or
   the size of the presentation's word monoid. *)
Theorem pca_finite:
  FINITE (pca_carrier ps R)
Proof
  qsuff_tac `pca_carrier ps R = set (MAP R ps)` >- simp[] >>
  simp[EXTENSION,SPECIFICATION,pca_carrier_def,MEM_MAP] >> metis_tac[]
QED
