Theory scopedFamilyGrowth
Ancestors scopedReplyFamily list rich_list pred_set option pair

(* NONE records a lexical evaluation failure. SOME [] records a defined
   family for which the current receiving cut already supplies every fact. *)
Definition sfg_residual_def:
  sfg_residual fs env cases = OPTION_MAP (sf_holes fs) (sf_require env cases)
End

Theorem sfg_holes_append:
  sf_holes fs (old ++ newCases) =
    sf_holes fs old ++ sf_holes (sf_holes fs old ++ fs) newCases
Proof
  simp[sf_holes_def,FILTER_APPEND_DISTRIB,REVERSE_APPEND,nub_append,
       FILTER_REVERSE,FILTER_FILTER,MEM_FILTER,MEM_APPEND] >>
  AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> metis_tac[]
QED

Triviality sfg_filter_nub:
  !l. FILTER P (nub l) = nub (FILTER P l)
Proof Induct >> rw[nub_def,MEM_FILTER] >> gvs[]
QED

Theorem sfg_after_funding:
  sf_holes (offers ++ fs) slots =
    FILTER (λf. ~MEM f offers) (sf_holes fs slots)
Proof
  simp[sf_holes_def,FILTER_REVERSE,sfg_filter_nub,FILTER_FILTER,MEM_APPEND] >>
  AP_TERM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> AP_THM_TAC >>
  AP_TERM_TAC >> simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem sfg_least_repair:
  sfg_residual (offers ++ fs) env cases = SOME [] <=>
  ?debt. sfg_residual fs env cases = SOME debt /\ set debt SUBSET set offers
Proof
  Cases_on `sf_require env cases` >>
  simp[sfg_residual_def,sfg_after_funding,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF]
QED

(* Stable order as well as set equality: earlier case IDs have the first
   claim on each missing triple. The extension requests only unpaid triples. *)
Theorem sfg_strengthen:
  sfg_residual fs env (old ++ extra) =
    OPTION_BIND (sfg_residual fs env old) (λdebt.
      OPTION_MAP (APPEND debt) (sfg_residual (debt ++ fs) env extra))
Proof
  Cases_on `sf_require env old` >> Cases_on `sf_require env extra` >>
  simp[sfg_residual_def,sf_require_append,sfg_holes_append]
QED

Definition sfg_stages_def:
  sfg_stages fs env [] = SOME [] /\
  sfg_stages fs env (cases::more) =
    OPTION_BIND (sfg_residual fs env cases) (λdebt.
      OPTION_MAP (APPEND debt) (sfg_stages (debt ++ fs) env more))
End

Theorem sfg_stages_exact:
  !parts fs. sfg_stages fs env parts = sfg_residual fs env (FLAT parts)
Proof
  Induct >- simp[sfg_stages_def,sfg_residual_def,sf_require_def,sf_require_with_def,sf_holes_def] >>
  simp[sfg_stages_def,sfg_strengthen]
QED

Theorem sfg_ready_intersection:
  sfg_residual (FILTER (λf. MEM f second) first) env cases = SOME [] <=>
  sfg_residual first env cases = SOME [] /\ sfg_residual second env cases = SOME []
Proof
  Cases_on `sf_require env cases` >> simp[sfg_residual_def] >>
  simp[sf_holes_empty,MEM_FILTER] >> metis_tac[]
QED

(* At an already paid return, strengthening preserves the older tagged
   observations. An enabled but unevaluable new case yields Unavailable.
   Only the determinate, unpaid part of the added family can yield Wait. *)
Theorem sfg_paid_prefix:
  sf_gate fs (SFEdition A v cs) q row j = SFPaid seen /\
  sf_extends (SFEdition A v cs) (SFEdition A u (cs ++ extra)) ==>
  sf_gate fs (SFEdition A u (cs ++ extra)) q row j =
    case sf_require (row::j) extra of NONE => SFUnavailable
    | SOME ds => if sf_holes fs ds = [] then SFPaid (seen ++ ds)
                 else SFWait (seen ++ ds) (sf_holes fs ds)
Proof
  rw[sf_gate_paid_iff,sf_extends_def] >>
  `sf_holes fs seen = []` by simp[sf_holes_empty] >>
  Cases_on `sf_require (row::j) extra` >>
  simp[sf_gate_def,sf_require_append,sfg_holes_append] >>
  gvs[EXISTS_MEM,EVERY_MEM] >> IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem sfg_extends_trans:
  sf_extends a b /\ sf_extends b c ==> sf_extends a c
Proof
  Cases_on `a` >> Cases_on `b` >> Cases_on `c` >>
  rw[sf_extends_def] >> gvs[] >> metis_tac[APPEND_ASSOC,arithmeticTheory.LESS_TRANS]
QED

Theorem sfg_edition_only:
  sf_gate fs (SFEdition A old cases) q row j =
  sf_gate fs (SFEdition A newVersion cases) q row j
Proof simp[sf_gate_def,sf_wf_def]
QED

(* Two different case programs and labels ask for the same ground when
   this invocation returns its argument. Funding that ground pays both. *)
Theorem sfg_equal_reply_collapses_debt:
  let cases = [SFCase 1 (SFBool T) (SFLit 8) (SFLit 4) SFArg;
               SFCase 2 (SFBool T) (SFLit 8) (SFLit 4) SFResult];
      q = [0;0;0;0;0;0;n]; row = q ++ [n];
      slots = [(1,8,4,n); (2,8,4,n)]
  in sf_gate [] (SFEdition SONat 1 cases) q row [] = SFWait slots [(8,4,n)] /\
     sf_gate [(8,4,n)] (SFEdition SONat 1 cases) q row [] = SFPaid slots
Proof EVAL_TAC
QED

(* A different receiving cut can revoke grounds for the older cases.
   Each new donation is sufficient exactly when it covers both the old
   gaps at that cut and the fresh gaps. Shared grounds count only once. *)
Theorem sfg_recut_gate_least:
  sf_gate oldCut (SFEdition A v cs) q row j = SFPaid seen /\
  sf_extends (SFEdition A v cs) (SFEdition A u (cs ++ extra)) /\
  sf_require (row::j) extra = SOME added ==>
  (sf_gate (offers ++ fs) (SFEdition A u (cs ++ extra)) q row j =
      SFPaid (seen ++ added) <=>
   set (sf_holes fs seen) UNION set (sf_holes fs added) SUBSET set offers)
Proof
  rw[sf_gate_paid_iff,sf_extends_def] >>
  simp[sf_require_append,SUBSET_DEF,MEM_APPEND,sf_holes_mem] >> metis_tac[]
QED

(* Replaying with a different reply can split one formerly shared payment:
   the argument obligation still holds and only the result obligation moves. *)
Theorem sfg_changed_reply_splits_debt:
  n <> m ==>
  let cases = [SFCase 1 (SFBool T) (SFLit 8) (SFLit 4) SFArg;
               SFCase 2 (SFBool T) (SFLit 8) (SFLit 4) SFResult];
      q = [0;0;0;0;0;0;n]; ed = SFEdition SONat 1 cases;
      slots = [(1,8,4,n); (2,8,4,m)]
  in sf_gate [(8,4,n)] ed q (q ++ [m]) [] = SFWait slots [(8,4,m)] /\
     sf_gate [(8,4,m);(8,4,n)] ed q (q ++ [m]) [] = SFPaid slots
Proof strip_tac >> EVAL_TAC >> simp[REV_DEF,nub_def]
QED
