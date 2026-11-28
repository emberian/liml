Theory presentedClockPartitionWords
Ancestors presentedClockPartition presentedClockPartitionRows presentedClockPermutation
  presentedClockObservation presentedClockDeductions list pair option arithmetic

(* The transport supplies only the forward action tables. Capture the
   computed inverse roster once, before evaluating any relator or reason. *)
Definition pcp_words_check_def:
  pcp_words_check n tables pairs reps rows =
    (pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
     case pcw_rows rows of NONE => F | SOME (reasons,edges) =>
       let inv = pcw_inverses tables in
       pcp_check n (GENLIST I (LENGTH tables)) (pcw_forward tables)
         (pcw_forward inv) (pcw_relations pairs) reps reasons edges)
End

Theorem pcw_wellformed:
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs ==>
  pco_wf (GENLIST I n) (GENLIST I (LENGTH tables))
    (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs)
Proof
  simp[pco_wf_def,MEM_GENLIST,pcw_legal_exact] >> metis_tac[pcw_actions_wf]
QED

Theorem pcp_words_validation:
  pcp_words_check n tables pairs reps rows <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  ?reasons edges. pcw_rows rows = SOME (reasons,edges) /\
    pcp_check n (GENLIST I (LENGTH tables)) (pcw_forward tables)
      (pcw_backward tables) (pcw_relations pairs) reps reasons edges
Proof
  Cases_on `pcw_rows rows` >> simp[pcp_words_check_def,pcw_backward_def] >>
  Cases_on `x` >> simp[]
QED

(* Every equality judgement on the accepted array has the semantics of a
   chain of the original presented equations in named signed contexts. *)
Theorem pcp_words_exact:
  pcp_words_check n tables pairs reps rows <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  (?reasons edges. pcw_rows rows = SOME (reasons,edges) /\
   pcp_prepared n (GENLIST I (LENGTH tables)) (pcw_forward tables)
      (pcw_backward tables) (pcw_relations pairs) reps reasons edges) /\
  !x y. x < n /\ y < n ==>
    (EL x reps = EL y reps <=>
     pco_related (GENLIST I n) (GENLIST I (LENGTH tables))
       (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs) x y)
Proof
  rewrite_tac[pcp_words_validation] >>
  Cases_on `pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs` >>
  fs[] >> metis_tac[pcw_wellformed,pcp_check_characterization]
QED

Theorem pcp_words_representative:
  pcp_words_check n tables pairs reps rows /\ x < n ==>
  LENGTH reps = n /\ EL x reps < n /\
  pco_related (GENLIST I n) (GENLIST I (LENGTH tables))
    (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs) x (EL x reps) /\
  !y. y < n /\ pco_related (GENLIST I n) (GENLIST I (LENGTH tables))
    (pcw_forward tables) (pcw_backward tables) (pcw_relations pairs) x y ==>
    EL x reps <= y
Proof
  strip_tac >>
  drule (iffLR pcp_words_validation) >> strip_tac >>
  drule_all pcp_checked_least >> strip_tac >>
  drule (iffLR pcp_words_exact) >> strip_tac >>
  metis_tac[pcp_prepared_shape]
QED

Triviality pcw_edges_count:
  !reasons done edges. pcp_edges ps ns f g rs done reasons = SOME edges ==>
    LENGTH edges = LENGTH done + LENGTH reasons
Proof
  Induct >> simp[pcp_edges_def] >> rpt gen_tac >>
  Cases_on `pcp_edge ps ns f g rs done h` >> simp[] >> strip_tac >>
  first_x_assum drule >> simp[]
QED

(* Encoding introduces no additional restriction on proofs. In particular,
   the completeness theorem for finite partitions carries over to the wire. *)
Theorem pcp_words_certifiable:
  (?rows. pcp_words_check n tables pairs reps rows) <=>
  pcw_actions n tables /\ pcw_legal (LENGTH tables) pairs /\
  ?reasons edges. pcp_check n (GENLIST I (LENGTH tables)) (pcw_forward tables)
    (pcw_backward tables) (pcw_relations pairs) reps reasons edges
Proof
  simp[pcp_words_validation,pcw_rows_exact,PULL_EXISTS] >>
  metis_tac[pcp_check_def,pcp_prepared_def,pcw_edges_count,LENGTH,ADD_CLAUSES]
QED

Theorem pcp_words_examples:
  pcp_words_check 4 [[1;2;3;0];[1;0;2;3]] [([],[2])] [0;0;0;0]
    [[0;1;0;0;0];[3;0;1;0;1];[2;3;1;1;1]] /\
  ~pcp_words_check 4 [[1;2;3;0];[1;0;2;3]] [([],[2])] [0;0;2;0]
    [[0;1;0;0;0];[3;0;1;0;1]] /\
  ~pcp_words_check 4 [[1;2;3;0];[1;0;2;3]] [([],[2])] [0;0;0;0]
    [[0;1;0;0;0];[3;0;1;1;1];[2;3;1;1;1]] /\
  ~pcp_words_check 2 [[0;0]] [] [0;1] [] /\
  ~pcp_words_check 2 [[1;0]] [([],[2])] [0;1] [] /\
  pcp_words_check 0 [] [] [] []
Proof EVAL_TAC
QED
