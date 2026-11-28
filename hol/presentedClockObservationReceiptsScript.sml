Theory presentedClockObservationReceipts
Ancestors presentedClockObservationSquares presentedClockObservation list pair option

(* It can be possible to carry a quotient value despite losing the actual
   replay. These two definitions compare the full instruction carried in
   each receipt and its physical endpoints under the chosen port. *)
Definition pct_cells_def:
  pct_cells ps ns f g rs qs nt u v rt j transport <=>
    !s x y. pco_endpoints ps ns f g rs s = SOME (x,y) ==>
      pco_endpoints qs nt u v rt (transport s) = SOME (j x,j y)
End
Definition pct_replays_def:
  pct_replays ps ns f g rs qs nt u v rt j transport <=>
    !log x y. pco_check ps ns f g rs x log = SOME y ==>
      pco_check qs nt u v rt (j x) (MAP transport log) = SOME (j y)
End
Theorem pct_exact:
  pct_cells ps ns f g rs qs nt u v rt j transport <=>
  pct_replays ps ns f g rs qs nt u v rt j transport
Proof
  eq_tac
  >- (rw[pct_replays_def] >> pop_assum mp_tac >> map_every qid_spec_tac [`y`,`x`,`log`] >>
      Induct >- simp[pco_check_def] >> simp[pco_cons] >> metis_tac[pct_cells_def]) >>
  simp[pct_cells_def,pct_replays_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_assum `!log x y. _` (qspecl_then [`[s]`,`x`,`y`] mp_tac) >>
  impl_tac >- simp[pco_check_def] >>
  simp[pco_cons] >> metis_tac[pco_check_def,SOME_11]
QED
Definition pct_move_def:
  pct_move j row phi (PCOStep i x w rev) = PCOStep (row i) (j x) (pcs_sub phi w) rev
End
Definition pct_equations_def:
  pct_equations rs rt row phi <=>
    !i. i < LENGTH rs ==> row i < LENGTH rt /\
      EL (row i) rt = (pcs_sub phi (FST (EL i rs)),pcs_sub phi (SND (EL i rs)))
End
Theorem pct_strict_words:
  pcs_port_data ps ns f g rs qs nt u v rt phi j /\ pct_equations rs rt row phi /\
  pcs_all ps ns f g phi j u v (=) ==>
  pct_replays ps ns f g rs qs nt u v rt j (pct_move j row phi)
Proof
  strip_tac >>
  `!w. pco_legal ns w ==> pco_legal nt (pcs_sub phi w)` by (fs[pcs_port_data_def] >> metis_tac[pcs_image_legal]) >>
  `!a b. pco_legal ns a /\ pco_legal ns b ==> pco_legal ns (a ++ b)` by simp[pco_legal_def] >>
  pure_rewrite_tac[GSYM pct_exact,pct_cells_def] >>
  Cases >> simp[pct_move_def,pco_endpoints_def,LET_THM,AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  fs[pcs_port_data_def,pct_equations_def,pcs_all_def] >>
  gvs[] >> simp[GSYM pcs_sub_append] >> metis_tac[]
QED
(* Re-presenting each relation in the opposite orientation leaves every
   class fixed. Its proof must flip the direction of every numbered cell.
   Applying this correction does not require inserting a new occurrence. *)
Definition pct_swap_def:
  pct_swap (a,b) = (b,a)
End
Theorem pct_swap_ends:
  pco_endpoints ps ns f g (MAP pct_swap rs) (pco_turn s) = pco_endpoints ps ns f g rs s
Proof
  Cases_on `s` >> rename1 `PCOStep i x w rev` >> Cases_on `i < LENGTH rs` >>
  simp[pco_endpoints_def,pco_turn_def,LET_THM,EL_MAP] >>
  Cases_on `EL i rs` >> Cases_on `rev` >> simp[pct_swap_def,CONJ_COMM]
QED
Theorem pct_swap_check:
  !cs x. pco_check ps ns f g (MAP pct_swap rs) x (MAP pco_turn cs) = pco_check ps ns f g rs x cs
Proof Induct >> simp[pco_check_def,pct_swap_ends] >> gen_tac >> gen_tac >>
  Cases_on `pco_endpoints ps ns f g rs h` >> simp[] >> PairCases_on `x'` >> simp[] >> rw[]
QED
Theorem pct_same_quotient:
  pco_related ps ns f g (MAP pct_swap rs) = pco_related ps ns f g rs
Proof
  `!s. pco_turn (pco_turn s) = s` by (Cases >> simp[pco_turn_def]) >>
  `!cs. MAP pco_turn (MAP pco_turn cs) = cs` by simp[MAP_MAP_o,combinTheory.o_DEF] >>
  simp[pco_related_def,FUN_EQ_THM] >> metis_tac[pct_swap_check]
QED
(* Even the identity map between identical quotient partitions can break
   an archived cell if its direction is carried unchanged. *)
Theorem pct_stale_direction:
  let ps = [F;T]; ns = [0n]; tick = K (λx:bool. ~x); rs = [([],[(T,0n)])];
      rt = MAP pct_swap rs; cell = PCOStep 0 F [] F
  in
    pco_wf ps ns tick tick rs /\ pco_wf ps ns tick tick rt /\
    pco_related ps ns tick tick rt = pco_related ps ns tick tick rs /\
    pco_check ps ns tick tick rs F [cell] = SOME T /\
    pco_check ps ns tick tick rt F [cell] = NONE /\
    pco_check ps ns tick tick rt F [pco_turn cell] = SOME T
Proof
  simp[LET_THM,pct_same_quotient,pct_swap_def,pco_wf_def,
       pco_legal_def,pco_word_def,pco_letter_def,pco_check_def,pco_endpoints_def,pco_turn_def,
       FORALL_BOOL] >> EVAL_TAC
QED
