Theory chartSafetyLoopReceipt
Ancestors chartSafetyGenerators chartSafetyArena arithmetic list rich_list option pair

(* A signed Python letter +(i+1) or -(i+1) is (T,i) or (F,i).
   A generator index is indispensable when several charts share endpoints. *)
Definition cgl_end_def:
  cgl_end forward row = if forward then cg_src row else cg_dst row
End

Definition cgl_move_def:
  cgl_move forward (CGEdge s t p) a =
    if forward then OPTION_MAP (λb. (t,b)) (oEL a p)
    else OPTION_MAP (λb. (s,b)) (INDEX_OF a p)
End

Definition cgl_step_def:
  cgl_step charts (forward,i) (s,a) =
    OPTION_BIND (oEL i charts) (λgen.
      OPTION_BIND (FIND (λr. cgl_end forward r = s) gen) (λr. cgl_move forward r a))
End

Definition cgl_replay_def:
  cgl_replay charts [] x = SOME x /\
  cgl_replay charts (l::w) x = OPTION_BIND (cgl_step charts l x) (cgl_replay charts w)
End

Definition cgl_hop_def:
  cgl_hop charts (forward,i) (s,a) (t,b) <=>
    i < LENGTH charts /\
     (if forward then cg_lifts (EL i charts) s a t b else cg_lifts (EL i charts) t b s a)
End

Definition cgl_walk_def:
  (cgl_walk charts [] x z <=> x = z) /\
  (cgl_walk charts (l::w) x z <=> ?y. cgl_hop charts l x y /\ cgl_walk charts w y z)
End

Triviality cgl_find_some:
  !xs r. FIND f xs = SOME r ==> MEM r xs /\ f r
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Triviality cgl_find_none:
  !xs. FIND f xs = NONE <=> !r. MEM r xs ==> ~f r
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Triviality cgl_generator_partial:
  cg_wellformed states charts /\ MEM gen charts ==> cg_partial_bijection gen
Proof simp[cg_wellformed_exact,cg_chart_iso_def] >> metis_tac[]
QED

Triviality cgl_find_exact:
  cg_partial_bijection gen ==>
  (FIND (λr. cgl_end dir r = s) gen = SOME r <=> MEM r gen /\ cgl_end dir r = s)
Proof
  strip_tac >> Cases_on `FIND (λr. cgl_end dir r = s) gen` >>
  gvs[cgl_find_none] >> imp_res_tac cgl_find_some >>
  Cases_on `dir` >> fs[cgl_end_def] >> metis_tac[cg_unique_row]
QED

Triviality cgl_index_distinct:
  ALL_DISTINCT p ==> (INDEX_OF b p = SOME a <=> a < LENGTH p /\ EL a p = b)
Proof
  simp[INDEX_OF_eq_SOME,EL_ALL_DISTINCT_EL_EQ] >> metis_tac[LESS_TRANS,prim_recTheory.LESS_REFL]
QED

Triviality cgl_row_distinct:
  cg_wellformed states charts /\ MEM gen charts /\ MEM (CGEdge s t p) gen ==>
  ALL_DISTINCT p
Proof
  strip_tac >> drule_all cg_row_permutation >> simp[EL_ALL_DISTINCT_EL_EQ]
QED

Theorem cgl_step_sound:
  cgl_step charts l x = SOME y ==> cgl_hop charts l x y
Proof
  PairCases_on `l` >> PairCases_on `x` >> PairCases_on `y` >>
  simp[cgl_step_def,OPTION_BIND_SOME,oEL_EQ_EL,cgl_hop_def,PULL_EXISTS] >>
  rpt strip_tac >> imp_res_tac cgl_find_some >>
  rename1 `FIND _ _ = SOME row` >> Cases_on `row` >> Cases_on `l0` >>
  gvs[cgl_move_def,cgl_end_def,cg_src_def,cg_dst_def,OPTION_MAP_EQ_SOME,
      INDEX_OF_eq_SOME,oEL_EQ_EL,cg_lifts_def] >> metis_tac[]
QED

Theorem cgl_step_complete:
  cg_wellformed states charts /\ cgl_hop charts l x y ==> cgl_step charts l x = SOME y
Proof
  PairCases_on `l` >> PairCases_on `x` >> PairCases_on `y` >>
  rw[cgl_hop_def] >>
  `MEM (EL l1 charts) charts` by metis_tac[MEM_EL] >>
  `cg_partial_bijection (EL l1 charts)` by metis_tac[cgl_generator_partial] >>
  fs[cg_lifts_def] >>
  simp[cgl_step_def,OPTION_BIND_SOME,oEL_EQ_EL,cgl_find_exact] >>
  metis_tac[cgl_move_def,cgl_end_def,cg_src_def,cg_dst_def,OPTION_MAP_EQ_SOME,
            oEL_EQ_EL,cgl_index_distinct,cgl_row_distinct]
QED

Theorem cgl_replay_exact:
  cg_wellformed states charts ==>
  !word x y. cgl_replay charts word x = SOME y <=> cgl_walk charts word x y
Proof
  strip_tac >> Induct >> simp[cgl_replay_def,cgl_walk_def,OPTION_BIND_SOME] >>
  metis_tac[cgl_step_complete,cgl_step_sound]
QED

(* Sections may be partial. The graph of the policy must be invariant under
   each named generator on its domain; the equivalence also covers inverses. *)
Definition cgl_equivariant_def:
  cgl_equivariant charts policy <=>
    !gen s a t b. MEM gen charts /\ cg_lifts gen s a t b ==>
       (policy s = SOME a <=> policy t = SOME b)
End

Theorem cgl_hop_policy:
  cgl_equivariant charts policy /\ cgl_hop charts l (s,a) (t,b) ==>
  (policy s = SOME a <=> policy t = SOME b)
Proof
  PairCases_on `l` >> Cases_on `l0` >>
  simp[cgl_equivariant_def,cgl_hop_def] >> metis_tac[MEM_EL]
QED

Theorem cgl_word_policy:
  !word s a t b. cgl_equivariant charts policy /\ cgl_walk charts word (s,a) (t,b) ==>
     (policy s = SOME a <=> policy t = SOME b)
Proof
  Induct >> simp[cgl_walk_def,EXISTS_PROD,PULL_EXISTS] >> metis_tac[cgl_hop_policy]
QED

Theorem cgl_displacing_loop:
  cg_wellformed states charts /\ cgl_equivariant charts policy /\
  cgl_replay charts word (s,a) = SOME (s,b) /\ b <> a ==> policy s <> SOME a
Proof metis_tac[cgl_replay_exact,cgl_word_policy,optionTheory.SOME_11]
QED

(* Neither generator is a loop. Their parallel rows differ by a 3-cycle.
   Choosing the inverse of the second row changes the slot in the return
   fiber; following the inverse of the first row restores it. *)
Theorem cgl_parallel_word_example:
  let node = λs. CGNode 3 T (REPLICATE 3 (CGMove T [s]));
      states = [node 0;node 1];
      charts = [[CGEdge 0 1 [0;1;2]];[CGEdge 0 1 [1;2;0]]]
  in cg_wellformed states charts /\
     cgl_replay charts [(T,0);(F,1)] (0,0) = SOME (0,2) /\
     cgl_replay charts [(T,0);(F,0)] (0,0) = SOME (0,0) /\
     cgl_replay charts [(F,1)] (0,0) = NONE
Proof EVAL_TAC
QED
