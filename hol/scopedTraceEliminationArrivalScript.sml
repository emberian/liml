Theory scopedTraceEliminationArrival
Ancestors scopedTraceEliminationGraph scopedTraceElimination list option pair

(* Both siblings are authenticated. Their scopes distinguish their
   publications in this graph. Interchanging the two leaf deliveries also
   changes the two parent pointers of the middle node. *)
Definition sta_swapped_def:
  sta_swapped =
    [([11],[(99,[8;7])],STGLeaf [1]);
     ([10],[(4,[7;7])],STGLeaf [1]);
     ([20],[(10,[7;7;7]);(99,[8;7])],STGFrom [(1,0,SOME [0;2]);(0,0,NONE)]);
     ([31],[(99,[8;7]);(8,[7;7])],STGFrom [(2,1,NONE);(2,0,SOME [1;0;1])])]
End
Definition sta_answer_def:
  sta_answer allowed g row = OPTION_MAP stg_marks (stg_extract 7 allowed g 4 3 row)
End
Theorem sta_address_and_arrival:
  let byScope = λi n. FST n <> [11];
      byPosition = λi n. i <> 1;
      answered = SOME [STEMark [10] 0 4 1;STEMark [20] 0 10 2;STEMark [31] 1 8 1]
  in
    sta_answer byScope stg_fork 1 = answered /\
    sta_answer byScope sta_swapped 1 = answered /\
    sta_answer byScope stg_fork 0 = NONE /\ sta_answer byScope sta_swapped 0 = NONE /\
    sta_answer byPosition stg_fork 1 = answered /\ sta_answer byPosition sta_swapped 1 = NONE /\
    OPTION_MAP FST (oEL 0 stg_fork) = SOME [10] /\
    OPTION_MAP FST (oEL 0 sta_swapped) = SOME [11]
Proof EVAL_TAC
QED

(* Different physical node indices do remain observable to an auditor.
   The addressed resident reads row occurrence, case label and alternative
   from its selected branch. It can see the same marks in both archives
   while an audit of the actual predecessor indices distinguishes them. *)
Theorem sta_provenance_renumbered:
  OPTION_MAP (MAP stg_index o stg_cells) (stg_extract 7 (λi n. T) stg_fork 4 3 1) =
     SOME [0;2;3] /\
  OPTION_MAP (MAP stg_index o stg_cells) (stg_extract 7 (λi n. T) sta_swapped 4 3 1) =
     SOME [1;2;3] /\
  sta_answer (λi n. T) stg_fork 1 = sta_answer (λi n. T) sta_swapped 1
Proof EVAL_TAC
QED
