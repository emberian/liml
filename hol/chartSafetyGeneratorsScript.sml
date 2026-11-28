Theory chartSafetyGenerators
Ancestors chartSafetyArena sorting list rich_list arithmetic

Theorem cg_forward_lift:
  cg_wellformed states charts /\ MEM (s,t) (cg_states charts) /\
  a < LENGTH (cg_moves (EL s states)) ==>
  ?b. b < LENGTH (cg_moves (EL t states)) /\
      MEM (s * cg_width states + a,t * cg_width states + b) (cg_edges states charts)
Proof
  strip_tac >> qpat_x_assum `MEM (s,t) _` (strip_assume_tac o REWRITE_RULE[cg_states_exact]) >>
  drule_all cg_row_permutation >> strip_tac >> qexists_tac `EL a p` >>
  conj_tac >- simp[] >> irule cg_slot_edge >> metis_tac[]
QED

Theorem cg_reverse_lift:
  cg_wellformed states charts /\ MEM (s,t) (cg_states charts) /\
  b < LENGTH (cg_moves (EL t states)) ==>
  ?a. a < LENGTH (cg_moves (EL s states)) /\
      MEM (s * cg_width states + a,t * cg_width states + b) (cg_edges states charts)
Proof
  strip_tac >> qpat_x_assum `MEM (s,t) _` (strip_assume_tac o REWRITE_RULE[cg_states_exact]) >>
  drule_all cg_row_permutation >> strip_tac >>
  qpat_x_assum `!b. _ ==> ?a. _` (qspec_then `b` mp_tac) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `a` >> conj_tac >- gvs[] >>
  qpat_x_assum `EL a p = b` (SUBST1_TAC o SYM) >>
  irule cg_slot_edge >> metis_tac[]
QED

(* Compare row occurrences, since even two identical rows at different
   positions are a malformed presentation of a generator. *)
Definition cg_partial_bijection_def:
  cg_partial_bijection gen <=>
    !i j. i < LENGTH gen /\ j < LENGTH gen /\
          (cg_src (EL i gen) = cg_src (EL j gen) \/
           cg_dst (EL i gen) = cg_dst (EL j gen)) ==> i = j
End

Theorem cg_partial_bijection_exact:
  cg_partial_bijection gen <=>
    ALL_DISTINCT (MAP cg_src gen) /\ ALL_DISTINCT (MAP cg_dst gen)
Proof
  simp[cg_partial_bijection_def,EL_ALL_DISTINCT_EL_EQ,EL_MAP] >> metis_tac[]
QED

Theorem cg_unique_row:
  cg_partial_bijection gen /\ MEM r gen /\ MEM q gen /\
  (cg_src r = cg_src q \/ cg_dst r = cg_dst q) ==> r = q
Proof
  simp[cg_partial_bijection_def,MEM_EL] >> metis_tac[]
QED

(* Source and target of a named action lift determine one another.
   This pertains to a single generator; parallel arrows from different
   generators may move the same input differently. *)
Definition cg_lifts_def:
  cg_lifts gen s a t b <=>
    ?p. MEM (CGEdge s t p) gen /\ a < LENGTH p /\ b = EL a p
End

Theorem cg_lift_functional:
  cg_partial_bijection gen /\ cg_lifts gen s a t b /\ cg_lifts gen s a v d ==>
  t = v /\ b = d
Proof
  rw[cg_lifts_def] >>
  `CGEdge s t p = CGEdge s v p'` by metis_tac[cg_unique_row,cg_src_def] >> gvs[]
QED

Theorem cg_lift_injective:
  cg_wellformed states charts /\ MEM gen charts /\
  cg_lifts gen s a t b /\ cg_lifts gen v d t b ==> s = v /\ a = d
Proof
  rw[cg_lifts_def] >>
  `cg_partial_bijection gen` by
    (fs[cg_wellformed_def,cg_generator_ok_def,EVERY_MEM,cg_partial_bijection_exact] >>
     metis_tac[]) >>
  `CGEdge s t p = CGEdge v t p'` by metis_tac[cg_unique_row,cg_dst_def] >>
  gvs[] >> drule_all cg_row_permutation >> strip_tac >> metis_tac[]
QED

Theorem cg_named_total_lift:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
  (!a. a < LENGTH (cg_moves (EL s states)) ==>
       ?!b. b < LENGTH (cg_moves (EL t states)) /\ cg_lifts gen s a t b) /\
  (!b. b < LENGTH (cg_moves (EL t states)) ==>
       ?!a. a < LENGTH (cg_moves (EL s states)) /\ cg_lifts gen s a t b)
Proof
  strip_tac >>
  `cg_partial_bijection gen` by
    (fs[cg_wellformed_def,cg_generator_ok_def,EVERY_MEM,cg_partial_bijection_exact] >>
     metis_tac[]) >>
  drule_all cg_row_permutation >> strip_tac >>
  `!a. a < LENGTH p ==> cg_lifts gen s a t (EL a p)`
    by (rw[cg_lifts_def] >> metis_tac[]) >>
  simp[EXISTS_UNIQUE_THM] >> metis_tac[cg_lift_injective,cg_lift_functional]
QED

(* A mathematical specification independent of list folds, table lookups
   with defaults, and the order in which successors are recorded. *)
Definition cg_chart_iso_def:
  cg_chart_iso states gen <=>
    cg_partial_bijection gen /\
    !s t p. MEM (CGEdge s t p) gen ==>
      s < LENGTH states /\ t < LENGTH states /\
      cg_kind (EL s states) = cg_kind (EL t states) /\
      cg_safe (EL s states) = cg_safe (EL t states) /\
      LENGTH p = LENGTH (cg_moves (EL s states)) /\
      PERM p (COUNT_LIST (LENGTH (cg_moves (EL t states)))) /\
      !a. a < LENGTH p ==>
        let l = EL a (cg_moves (EL s states));
            r = EL (EL a p) (cg_moves (EL t states))
        in cg_consent l = cg_consent r /\
           (!u. MEM u (cg_targets l) ==>
                ?v q. MEM v (cg_targets r) /\ MEM (CGEdge u v q) gen) /\
           (!v. MEM v (cg_targets r) ==>
                ?u q. MEM u (cg_targets l) /\ MEM (CGEdge u v q) gen)
End

Triviality cg_every_rows:
  EVERY f gen <=> !s t p. MEM (CGEdge s t p) gen ==> f (CGEdge s t p)
Proof simp[EVERY_MEM] >> metis_tac[cg_chart_nchotomy]
QED

Theorem cg_generator_exact:
  cg_generator_ok states gen <=> cg_chart_iso states gen
Proof
  simp[cg_generator_ok_def,cg_chart_iso_def,cg_partial_bijection_exact,cg_every_rows,
       cg_row_exact,cg_transfer_exact,cg_perm_list,LET_THM,CONJ_ASSOC]
QED

Theorem cg_wellformed_exact:
  cg_wellformed states charts <=>
    (!q. MEM q states ==>
      cg_kind q < 4 /\ (cg_kind q < 2 ==> cg_moves q = []) /\
      !a. MEM a (cg_moves q) ==>
        ALL_DISTINCT (cg_targets a) /\ !t. MEM t (cg_targets a) ==> t < LENGTH states) /\
    (!gen. MEM gen charts ==> cg_chart_iso states gen)
Proof
  simp[cg_wellformed_def,cg_generator_exact,cg_node_ok_def,EVERY_MEM,NULL_EQ] >>
  metis_tac[NOT_LESS]
QED
