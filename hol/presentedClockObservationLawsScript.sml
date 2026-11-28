Theory presentedClockObservationLaws
Ancestors presentedClockObservation scopedInteractionDescent list pair option

(* An elementary oriented equation at any pivot, in any lawful suffix.
   The opposite direction of this relation is also a legal chain cell. *)
Definition pcl_head_def:
  pcl_head ps ns f g rs x y <=>
    ?pivot suffix u v. MEM pivot ps /\ pco_legal ns suffix /\ MEM (u,v) rs /\
      pco_legal ns u /\ pco_legal ns v /\
      x = pco_word f g (u ++ suffix) pivot /\ y = pco_word f g (v ++ suffix) pivot
End
Theorem pcl_head_cell:
  pcl_head ps ns f g rs x y ==> ?s. pco_endpoints ps ns f g rs s = SOME (x,y)
Proof
  rw[pcl_head_def] >>
  Q.SUBGOAL_THEN `?i. i < LENGTH rs /\ EL i rs = (u,v)` strip_assume_tac >- metis_tac[MEM_EL] >>
  qexists_tac `PCOStep i pivot suffix F` >> simp[pco_endpoints_def,LET_THM]
QED
Theorem pcl_cell_head:
  pco_endpoints ps ns f g rs s = SOME (x,y) ==>
    pcl_head ps ns f g rs x y \/ pcl_head ps ns f g rs y x
Proof
  Cases_on `s` >> rename1 `PCOStep i pivot suffix rev` >>
  Cases_on `EL i rs` >> Cases_on `rev` >> simp[pco_endpoints_def,LET_THM,AllCaseEqs(),pcl_head_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[MEM_EL]
QED
Theorem pcl_cell_exact:
  (?s. pco_endpoints ps ns f g rs s = SOME (x,y)) <=>
  pcl_head ps ns f g rs x y \/ pcl_head ps ns f g rs y x
Proof metis_tac[pcl_cell_head,pcl_head_cell,pco_turn_ends]
QED
Triviality pcl_head_member:
  pco_wf ps ns f g rs /\ pcl_head ps ns f g rs x y ==> MEM x ps /\ MEM y ps
Proof rw[pcl_head_def] >> metis_tac[pco_word_append,pco_word_member]
QED
Theorem pcl_single:
  pco_endpoints ps ns f g rs s = SOME (x,y) ==> pco_related ps ns f g rs x y
Proof strip_tac >> simp[pco_related_def] >> qexists_tac `[s]` >> simp[pco_check_def]
QED
Theorem pcl_relation:
  MEM pivot ps /\ MEM (u,v) rs /\ pco_legal ns u /\ pco_legal ns v ==>
  pco_related ps ns f g rs (pco_word f g u pivot) (pco_word f g v pivot)
Proof
  strip_tac >> irule pcl_single >>
  irule pcl_head_cell >> simp[pcl_head_def] >>
  qexistsl_tac [`pivot`,`[]`,`u`,`v`] >> simp[pco_legal_def]
QED
(* Least congruence. Only postcomposition by a named signed letter is
   assumed. Induction supplies arbitrary lawful contexts and paths. *)
Definition pcl_congruence_def:
  pcl_congruence ps ns f g rs R <=>
    (!x. R x x) /\ (!x y. R x y ==> R y x) /\ (!x y z. R x y /\ R y z ==> R x z) /\
    (!s x y. MEM (SND s) ns /\ R x y ==> R (pco_letter f g s x) (pco_letter f g s y)) /\
    (!x u v. MEM x ps /\ MEM (u,v) rs /\ pco_legal ns u /\ pco_legal ns v ==>
       R (pco_word f g u x) (pco_word f g v x))
End
Theorem pcl_word_congruence:
  pcl_congruence ps ns f g rs R ==>
  !w x y. pco_legal ns w /\ R x y ==> R (pco_word f g w x) (pco_word f g w y)
Proof strip_tac >> Induct >> simp[pco_word_def,pco_legal_def] >> metis_tac[pco_legal_def,pcl_congruence_def]
QED
Triviality pcl_congruence_cell:
  pcl_congruence ps ns f g rs R ==>
  !s x y. pco_endpoints ps ns f g rs s = SOME (x,y) ==> R x y
Proof
  strip_tac >> qpat_x_assum `pcl_congruence _ _ _ _ _ _` (fn th =>
    assume_tac (MATCH_MP pcl_word_congruence th) >> strip_assume_tac (REWRITE_RULE[pcl_congruence_def] th)) >>
  `!x y. pcl_head ps ns f g rs x y ==> R x y` by
    (rw[pcl_head_def,pco_word_append] >> qpat_assum `!w x y. pco_legal _ _ /\ _ ==> _` irule >> simp[]) >>
  rpt strip_tac >> drule pcl_cell_head >> metis_tac[]
QED
Theorem pcl_least:
  pcl_congruence ps ns f g rs R ==> !x y. pco_related ps ns f g rs x y ==> R x y
Proof
  strip_tac >>
  `!cs x y. pco_check ps ns f g rs x cs = SOME y ==> R x y` suffices_by metis_tac[pco_related_def] >>
  Induct >- (simp[pco_check_def] >> metis_tac[pcl_congruence_def]) >>
  simp[pco_cons] >> metis_tac[pcl_congruence_def,pcl_congruence_cell]
QED
Theorem pcl_generated:
  pcl_congruence ps ns f g rs (pco_related ps ns f g rs)
Proof
  simp[pcl_congruence_def,pco_equivalence,pcl_relation] >>
  rpt strip_tac >- metis_tac[pco_equivalence] >>
  Q.SUBGOAL_THEN `pco_legal ns [s]` assume_tac >- simp[pco_legal_def] >>
  mp_tac (Q.INST [`w` |-> `[s]`] pco_stable) >>
  simp[pco_word_def]
QED
Definition pcl_obeys_def:
  pcl_obeys ps ns f g rs obs <=>
    !x y. pcl_head ps ns f g rs x y ==> obs x = obs y
End
Theorem pcl_constant:
  pcl_obeys ps ns f g rs obs <=>
  !x y. pco_related ps ns f g rs x y ==> obs x = obs y
Proof
  eq_tac
  >- (strip_tac >>
      `!cs x y. pco_check ps ns f g rs x cs = SOME y ==> obs x = obs y`
        suffices_by metis_tac[pco_related_def] >>
      Induct >- simp[pco_check_def] >>
      simp[pco_cons] >> metis_tac[pcl_cell_head,pcl_obeys_def]) >>
  metis_tac[pcl_head_cell,pcl_single,pcl_obeys_def]
QED
(* Observe equation replacement within any program prefix/suffix. Prefix
   evaluation merely selects a reached pivot; endpoints retain the same
   suffix. In particular, obs need not be invariant under taking a step. *)
Theorem pcl_substitutions:
  pco_wf ps ns f g rs ==>
  (pcl_obeys ps ns f g rs obs <=>
    !pivot pre u v post. MEM pivot ps /\ pco_legal ns pre /\ MEM (u,v) rs /\ pco_legal ns post ==>
       obs (pco_word f g (pre ++ u ++ post) pivot) = obs (pco_word f g (pre ++ v ++ post) pivot))
Proof
  strip_tac >> eq_tac
  >- (rw[pcl_obeys_def] >> first_x_assum irule >>
      simp[pcl_head_def] >> qexistsl_tac [`pco_word f g pre pivot`,`post`,`u`,`v`] >>
      simp[pco_word_append] >> metis_tac[pco_word_member,pco_wf_def]) >>
  strip_tac >> rw[pcl_obeys_def,pcl_head_def] >>
  qpat_assum `!pivot pre u v post. _` (qspecl_then [`pivot`,`[]`,`u`,`v`,`suffix`] mp_tac) >>
  impl_tac >- simp[pco_legal_def] >> simp[]
QED
Triviality pcl_representatives:
  (?q. !x. MEM x ps ==> q (pco_related ps ns f g rs x) = obs x) <=>
  !x y. MEM x ps /\ MEM y ps /\ pco_related ps ns f g rs x y ==> obs x = obs y
Proof
  `sid_descends (λx. MEM x ps) (pco_related ps ns f g rs) obs <=>
    !x y. MEM x ps /\ MEM y ps /\ pco_related ps ns f g rs x y ==> obs x = obs y`
    by simp[sid_descends_def,pco_class_eq] >> pop_assum mp_tac >> simp[sid_factor]
QED
Theorem pcl_factor:
  pco_wf ps ns f g rs ==>
  (pcl_obeys ps ns f g rs obs <=> ?q. !x. MEM x ps ==> q (pco_related ps ns f g rs x) = obs x)
Proof
  strip_tac >> pure_rewrite_tac[pcl_representatives] >>
  eq_tac >- (pure_rewrite_tac[pcl_constant] >> metis_tac[]) >>
  strip_tac >> rw[pcl_obeys_def] >> first_x_assum irule >>
  metis_tac[pcl_head_member,pcl_head_cell,pcl_single]
QED
Theorem pcl_break_in_chain:
  !cs x y. pco_check ps ns f g rs x cs = SOME y /\ obs x <> obs y ==>
  ?s u v. MEM s cs /\ pco_endpoints ps ns f g rs s = SOME (u,v) /\ obs u <> obs v
Proof Induct >- simp[pco_check_def] >> simp[pco_cons] >> metis_tac[]
QED
Theorem pcl_separating_chain:
  ~(?q. !x. MEM x ps ==> q (pco_related ps ns f g rs x) = obs x) <=>
  ?x y cs. MEM x ps /\ MEM y ps /\ pco_check ps ns f g rs x cs = SOME y /\ obs x <> obs y /\
    ?s u v. MEM s cs /\ pco_endpoints ps ns f g rs s = SOME (u,v) /\ obs u <> obs v
Proof
  pure_rewrite_tac[pcl_representatives,pco_related_def] >>
  metis_tac[pcl_break_in_chain]
QED
