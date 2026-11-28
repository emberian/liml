Theory presentedClockGraphWitness
Ancestors presentedClockPartitionWords presentedClockPartitionRows presentedClockPartition
  presentedClockPartitionClosure presentedClockComponents presentedClockDeductions
  presentedClockObservationSquares presentedClockObservation presentedClockPermutation
  chartSafetyArena list rich_list indexedLists pair arithmetic

(* A certificate with no merge edges asks whether the relators already hold
   on the physical points. The labels form the identity even off the roster. *)
Theorem pcg_discrete:
  pcp_words_check n tables pairs (GENLIST I n) [] <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  !u v x. MEM (u,v) (pcw_relations pairs) /\ x < n ==>
    pco_word (pcw_forward tables) (pcw_backward tables) u x =
    pco_word (pcw_forward tables) (pcw_backward tables) v x
Proof
  `pcp_label (GENLIST I n) = I` by
    (simp[FUN_EQ_THM,pcp_label_def] >> rw[] >> simp[EL_GENLIST]) >>
  simp[pcp_words_validation,pcw_rows_def,pcp_check_def,pcp_prepared_def,
       pcp_edges_def,pcp_closed_spec]
QED

Definition pcg_index_def:
  pcg_index m d s b = (d*m+s)*2+b
End
Definition pcg_at_def:
  pcg_at m act x = act ((x DIV 2) DIV m) ((x DIV 2) MOD m) (x MOD 2)
End
Theorem pcg_at_index:
  s < m /\ b < 2 ==> pcg_at m act (pcg_index m d s b) = act d s b
Proof strip_tac >> asm_simp_tac bool_ss [pcg_index_def,pcg_at_def,DIV_MULT,MOD_MULT]
QED
Theorem pcg_split:
  x < n*m*2 ==> ?d s b. d < n /\ s < m /\ b < 2 /\ x = pcg_index m d s b
Proof
  strip_tac >> Cases_on `m = 0` >> gvs[] >>
  qexistsl_tac [`(x DIV 2) DIV m`,`(x DIV 2) MOD m`,`x MOD 2`] >>
  simp[DIV_LT_X,pcg_index_def] >>
  `0 < m` by decide_tac >> mp_tac (Q.SPEC `x DIV 2` (MATCH_MP DIVISION (ASSUME “0 < m”))) >>
  mp_tac (Q.SPEC `x` (MATCH_MP DIVISION (DECIDE “0 < 2”))) >> simp[]
QED
Theorem pcg_index_bound:
  d < n /\ s < m /\ b < 2 ==> pcg_index m d s b < n*m*2
Proof
  strip_tac >>
  `SUC d * m <= n * m` by simp[LE_MULT_RCANCEL] >>
  pop_assum (mp_tac o PURE_REWRITE_RULE [MULT_CLAUSES]) >> simp[pcg_index_def]
QED

(* The bit marks precisely the graph of the given (possibly many-to-one)
   map. Reading at the graph point tests the forward implication; testing
   all other source coordinates uses injectivity of the source motion. *)
Definition pcg_bit_def:
  pcg_bit f d s b = if s = f d then 1-b else b
End
Theorem pcg_bit_bound:
  b < 2 ==> pcg_bit f d s b < 2
Proof rw[pcg_bit_def] >> decide_tac
QED
Theorem pcg_bit_twice:
  b < 2 ==> pcg_bit f d s (pcg_bit f d s b) = b
Proof rw[pcg_bit_def] >> decide_tac
QED
Theorem pcg_bits_exact:
  (!d. d < n ==> f d < m) /\
  (!x y. x < m /\ y < m /\ old x = old y ==> x = y) ==>
  ((!d s b. d < n /\ s < m /\ b < 2 ==>
      pcg_bit f d s b = pcg_bit f' (fresh d) (old s) b) <=>
   !d. d < n ==> f' (fresh d) = old (f d))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> first_x_assum (qspecl_then [`d`,`f d`,`0`] mp_tac) >>
      simp[pcg_bit_def] >> rw[] >> gvs[]) >>
  rpt strip_tac >> simp[pcg_bit_def] >> metis_tac[]
QED

(* The two input charts have independent sizes and independent rosters of
   generators. A direction bit is the one used by pco_word and pcw_code. *)
Definition pcg_step_def:
  pcg_step ts p j x = pco_letter (pcw_forward ts) (pcw_backward ts) (p,j) x
End
Definition pcg_word_def:
  pcg_word ts = pco_word (pcw_forward ts) (pcw_backward ts)
End
Definition pcg_legal_def:
  pcg_legal ts w = pco_legal (GENLIST I (LENGTH ts)) w
End
Theorem pcg_step_wf:
  pcw_actions n ts /\ j < LENGTH ts /\ x < n ==>
  pcg_step ts p j x < n /\ pcg_step ts (~p) j (pcg_step ts p j x) = x
Proof Cases_on `p` >> simp[pcg_step_def,pco_letter_def] >> metis_tac[pcw_actions_wf]
QED
Theorem pcg_word_wf:
  pcw_actions n ts /\ pcg_legal ts w ==>
  (!x. x < n ==> pcg_word ts w x < n) /\
  (!x y. x < n /\ y < n /\ pcg_word ts w x = pcg_word ts w y ==> x = y)
Proof
  strip_tac >>
  `pco_wf (GENLIST I n) (GENLIST I (LENGTH ts))
          (pcw_forward ts) (pcw_backward ts) []` by
    (simp[pco_wf_def] >> metis_tac[pcw_actions_wf]) >>
  fs[pcg_legal_def,pcg_word_def] >>
  metis_tac[pco_word_member,pcp_point,pcs_cancel]
QED

Definition pcg_move_def:
  pcg_move m os ns f f' p j = pcg_at m (λd s b.
    if j < LENGTH os then pcg_index m d (pcg_step os p j s) b
    else if j < LENGTH os + LENGTH ns then
      pcg_index m (pcg_step ns p (j - LENGTH os) d) s b
    else pcg_index m d s (pcg_bit (if j = LENGTH os + LENGTH ns then f else f') d s b))
End
Definition pcg_tables_def:
  pcg_tables n m os ns f f' =
    GENLIST (λj. GENLIST (pcg_move m os ns f f' T j) (n*m*2))
            (LENGTH os + LENGTH ns + 2)
End
Theorem pcg_move_wf:
  pcw_actions m os /\ pcw_actions n ns /\ x < n*m*2 ==>
  pcg_move m os ns f f' p j x < n*m*2 /\
  pcg_move m os ns f f' (~p) j (pcg_move m os ns f f' p j x) = x
Proof
  strip_tac >> drule pcg_split >> disch_then (qx_choose_then `d` (qx_choose_then `s` (qx_choose_then `b` strip_assume_tac))) >>
  qpat_x_assum `x = _` SUBST_ALL_TAC >>
  Cases_on `j < LENGTH os`
  >- (`pcg_step os p j s < m /\ pcg_step os (~p) j (pcg_step os p j s) = s`
        by metis_tac[pcg_step_wf] >>
      asm_simp_tac bool_ss [pcg_move_def,pcg_at_index,pcg_index_bound]) >>
  Cases_on `j < LENGTH os + LENGTH ns`
  >- (`j - LENGTH os < LENGTH ns` by decide_tac >>
      `pcg_step ns p (j - LENGTH os) d < n /\
        pcg_step ns (~p) (j - LENGTH os) (pcg_step ns p (j - LENGTH os) d) = d`
        by metis_tac[pcg_step_wf] >>
      asm_simp_tac bool_ss [pcg_move_def,pcg_at_index,pcg_index_bound]) >>
  asm_simp_tac bool_ss [pcg_move_def,pcg_at_index,pcg_bit_bound,pcg_bit_twice,pcg_index_bound]
QED

val move_pos = SIMP_RULE bool_ss [] (Q.INST [`p` |-> `T`] pcg_move_wf);
val move_neg = SIMP_RULE bool_ss [] (Q.INST [`p` |-> `F`] pcg_move_wf);

Triviality pcg_perm:
  (!x. x < N ==> pos x < N /\ neg (pos x) = x) /\
  (!x. x < N ==> neg x < N /\ pos (neg x) = x) ==>
  cg_perm_ok N N (GENLIST pos N)
Proof
  simp[cg_perm_ok_def,ALL_DISTINCT_GENLIST,EVERY_MEM,MEM_GENLIST,MEM_COUNT_LIST] >>
  metis_tac[]
QED
Theorem pcg_tables_actions:
  pcw_actions m os /\ pcw_actions n ns ==>
  pcw_actions (n*m*2) (pcg_tables n m os ns f f')
Proof
  strip_tac >> asm_simp_tac bool_ss [pcw_actions_def,pcg_tables_def,EVERY_EL,LENGTH_GENLIST,EL_GENLIST] >>
  qx_gen_tac `j` >> strip_tac >> irule pcg_perm >>
  qexists_tac `pcg_move m os ns f f' F j` >>
  rpt strip_tac >> mp_tac move_pos >> mp_tac move_neg >> asm_simp_tac bool_ss []
QED
Theorem pcg_tables_forward:
  j < LENGTH os + LENGTH ns + 2 /\ x < n*m*2 ==>
  pcw_forward (pcg_tables n m os ns f f') j x = pcg_move m os ns f f' T j x
Proof simp[pcg_tables_def,pcw_forward_def,oEL_THM,EL_GENLIST]
QED
Theorem pcg_tables_step:
  pcw_actions m os /\ pcw_actions n ns /\ j < LENGTH os + LENGTH ns + 2 /\
  x < n*m*2 ==>
  pcg_step (pcg_tables n m os ns f f') p j x = pcg_move m os ns f f' p j x
Proof
  strip_tac >> Cases_on `p` >> simp[pcg_step_def,pco_letter_def,pcg_tables_forward] >>
  `pcw_actions (n*m*2) (pcg_tables n m os ns f f')` by metis_tac[pcg_tables_actions] >>
  `j < LENGTH (pcg_tables n m os ns f f')` by simp[pcg_tables_def] >>
  `pcg_move m os ns f f' F j x < n*m*2 /\
    pcg_move m os ns f f' T j (pcg_move m os ns f f' F j x) = x`
    by metis_tac[move_neg] >>
  metis_tac[pcg_tables_forward,pcw_actions_wf]
QED

Definition pcg_raise_def:
  pcg_raise k (p,j:num) = (p,k+j)
End
Definition pcg_both_def:
  pcg_both k u v = u ++ MAP (pcg_raise k) v
End
Definition pcg_rel_def:
  pcg_rel k h u v =
    let w = pcg_both k u v in
      [(MAP pcw_code ((T,k+h)::w), MAP pcw_code (w ++ [(T,k+h+1)]))]
End
Theorem pcg_rel_decode:
  pcw_relations (pcg_rel k h u v) =
    [((T,k+h)::pcg_both k u v, pcg_both k u v ++ [(T,k+h+1)])]
Proof
  simp[pcw_relations_def,pcg_rel_def,MAP_MAP_o,combinTheory.o_DEF,MAP_ID]
QED
Triviality pcg_legal_cons:
  pcg_legal ts ((p,j)::w) <=> j < LENGTH ts /\ pcg_legal ts w
Proof simp[pcg_legal_def,pco_legal_def]
QED
Triviality pcg_step_cons:
  pcg_word ts ((p,j)::w) x = pcg_word ts w (pcg_step ts p j x)
Proof simp[pcg_word_def,pcg_step_def,pco_word_def]
QED
Triviality pcg_step_old:
  pcw_actions m os /\ pcw_actions n ns /\ d < n /\ s < m /\ b < 2 /\ j < LENGTH os ==>
  pcg_step (pcg_tables n m os ns f f') p j (pcg_index m d s b) =
  pcg_index m d (pcg_step os p j s) b
Proof
  strip_tac >> `j < LENGTH os + LENGTH ns + 2` by decide_tac >>
  `pcg_index m d s b < n*m*2` by metis_tac[pcg_index_bound] >>
  asm_simp_tac bool_ss [pcg_tables_step,pcg_move_def,pcg_at_index]
QED
Triviality pcg_step_new:
  pcw_actions m os /\ pcw_actions n ns /\ d < n /\ s < m /\ b < 2 /\ j < LENGTH ns ==>
  pcg_step (pcg_tables n m os ns f f') p (LENGTH os + j) (pcg_index m d s b) =
  pcg_index m (pcg_step ns p j d) s b
Proof
  strip_tac >> `pcg_index m d s b < n*m*2` by metis_tac[pcg_index_bound] >>
  simp[pcg_tables_step,pcg_move_def,pcg_at_index]
QED
Theorem pcg_source_word:
  pcw_actions m os /\ pcw_actions n ns ==>
  !u d s b. pcg_legal os u /\ d < n /\ s < m /\ b < 2 ==>
    pcg_word (pcg_tables n m os ns f f') u (pcg_index m d s b) =
      pcg_index m d (pcg_word os u s) b
Proof
  strip_tac >> Induct >- simp[pcg_word_def,pco_word_def] >>
  PairCases >> asm_simp_tac bool_ss [pcg_legal_cons,pcg_step_cons] >>
  rpt strip_tac >> asm_simp_tac bool_ss [pcg_step_old,pcg_step_wf]
QED
Theorem pcg_receiving_word:
  pcw_actions m os /\ pcw_actions n ns ==>
  !v d s b. pcg_legal ns v /\ d < n /\ s < m /\ b < 2 ==>
    pcg_word (pcg_tables n m os ns f f') (MAP (pcg_raise (LENGTH os)) v) (pcg_index m d s b) =
      pcg_index m (pcg_word ns v d) s b
Proof
  strip_tac >> Induct >- simp[pcg_word_def,pco_word_def] >>
  PairCases >> asm_simp_tac bool_ss [MAP,pcg_legal_cons,pcg_raise_def,pcg_step_cons] >>
  rpt strip_tac >> asm_simp_tac bool_ss [pcg_step_new,pcg_step_wf]
QED

Triviality pcg_word_append:
  pcg_word ts (a ++ b) x = pcg_word ts b (pcg_word ts a x)
Proof simp[pcg_word_def,pco_word_append]
QED

Theorem pcg_both_word:
  pcw_actions m os /\ pcw_actions n ns /\ pcg_legal os u /\ pcg_legal ns v /\
  d < n /\ s < m /\ b < 2 ==>
  pcg_word (pcg_tables n m os ns f f') (pcg_both (LENGTH os) u v) (pcg_index m d s b) =
    pcg_index m (pcg_word ns v d) (pcg_word os u s) b
Proof
  strip_tac >>
  `pcg_word os u s < m` by metis_tac[pcg_word_wf] >>
  asm_simp_tac bool_ss [pcg_both_def,pcg_word_append,
    pcg_source_word,pcg_receiving_word]
QED

Triviality pcg_flag_steps:
  pcw_actions m os /\ pcw_actions n ns /\ d < n /\ s < m /\ b < 2 ==>
  pcg_step (pcg_tables n m os ns f f') T (LENGTH os + LENGTH ns) (pcg_index m d s b) =
    pcg_index m d s (pcg_bit f d s b) /\
  pcg_step (pcg_tables n m os ns f f') T (LENGTH os + LENGTH ns + 1) (pcg_index m d s b) =
    pcg_index m d s (pcg_bit f' d s b)
Proof
  strip_tac >> `pcg_index m d s b < n*m*2` by metis_tac[pcg_index_bound] >>
  simp[pcg_tables_step,pcg_move_def,pcg_at_index]
QED
Triviality pcg_word_nil[simp]:
  pcg_word ts [] x = x
Proof simp[pcg_word_def,pco_word_def]
QED
Theorem pcg_rel_point:
  pcw_actions m os /\ pcw_actions n ns /\ pcg_legal os u /\ pcg_legal ns v /\
  d < n /\ s < m /\ b < 2 ==>
  (let ts = pcg_tables n m os ns f f'; w = pcg_both (LENGTH os) u v;
       j = LENGTH os + LENGTH ns; x = pcg_index m d s b in
    pcg_word ts ((T,j)::w) x = pcg_word ts (w ++ [(T,j+1)]) x <=>
    pcg_bit f d s b = pcg_bit f' (pcg_word ns v d) (pcg_word os u s) b)
Proof
  strip_tac >>
  `pcg_word os u s < m /\ pcg_word ns v d < n` by metis_tac[pcg_word_wf] >>
  asm_simp_tac bool_ss [LET_THM,pcg_step_cons,pcg_word_append,pcg_word_nil,
    pcg_flag_steps,pcg_bit_bound,pcg_both_word] >>
  simp[pcg_index_def]
QED
Triviality pcg_rel_legal:
  pcg_legal os u /\ pcg_legal ns v ==>
  pcw_legal (LENGTH (pcg_tables n m os ns f f')) (pcg_rel (LENGTH os) (LENGTH ns) u v)
Proof
  simp[pcg_tables_def,pcw_legal_exact,pcg_rel_decode,pcg_both_def,
       pcg_legal_def,pco_legal_def,EVERY_MAP,EVERY_MEM,FORALL_PROD,
       pcg_raise_def,combinTheory.o_DEF,MEM_MAP,EXISTS_PROD] >> rpt strip_tac >>
  gvs[] >> res_tac >> decide_tac
QED

Triviality pcg_forall:
  (!x. x < n*m*2 ==> P x) <=>
  !d s b. d < n /\ s < m /\ b < 2 ==> P (pcg_index m d s b)
Proof metis_tac[pcg_split,pcg_index_bound]
QED

(* This is the framed physical square for arbitrary independently signed
   words. The receiving and source rosters need not have the same size. *)
Theorem pcg_check_transport:
  pcw_actions m os /\ pcw_actions n ns /\ pcg_legal os u /\ pcg_legal ns v /\
  (!d. d < n ==> f d < m) ==>
  (pcp_words_check (n*m*2) (pcg_tables n m os ns f f')
     (pcg_rel (LENGTH os) (LENGTH ns) u v) (GENLIST I (n*m*2)) [] <=>
   !d. d < n ==> f' (pcg_word ns v d) = pcg_word os u (f d))
Proof
  strip_tac >>
  asm_simp_tac bool_ss [pcg_discrete,pcg_tables_actions,pcg_rel_legal,pcg_rel_decode] >>
  simp_tac bool_ss [MEM,PAIR_EQ,GSYM pcg_word_def] >>
  `(!d s b. d < n /\ s < m /\ b < 2 ==>
      pcg_bit f d s b = pcg_bit f' (pcg_word ns v d) (pcg_word os u s) b) <=>
    !d. d < n ==> f' (pcg_word ns v d) = pcg_word os u (f d)`
    by (irule pcg_bits_exact >> metis_tac[pcg_word_wf]) >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  CONV_TAC (LAND_CONV (HO_REWR_CONV pcg_forall)) >>
  eq_tac >> rpt strip_tac >>
  mp_tac (REWRITE_RULE [LET_THM] pcg_rel_point) >> asm_simp_tac bool_ss []
QED
