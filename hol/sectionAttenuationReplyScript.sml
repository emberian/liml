Theory sectionAttenuationReply
Ancestors sectionViewWire sectionDisclosure interactionResidentParts list option pair arithmetic

(* One audit trace records the queries in actual execution order, including
   repetitions. Its count is the number of complete three-word queries. *)
Definition saw_get_query_def:
  saw_get_query (tag::a::b::rest) =
    OPTION_MAP (λq. (q,rest)) (svw_get_query [tag;a;b]) /\
  saw_get_query _ = NONE
End

Theorem saw_query_exact:
  ird_exact saw_get_query svw_put_query
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >>
  Cases_on `xs` >> simp[saw_get_query_def,svw_put_query_def] >>
  Cases_on `t` >> simp[saw_get_query_def,svw_put_query_def] >>
  Cases_on `t'` >> simp[saw_get_query_def,OPTION_MAP_EQ_SOME,svw_query_exact,svw_put_query_def] >>
  metis_tac[]
QED

Definition saw_put_trace_def:
  saw_put_trace trace = iwr_list svw_put_query trace
End
Definition saw_get_trace_def:
  saw_get_trace xs = ird_list saw_get_query xs
End

Theorem saw_trace_exact:
  ird_exact saw_get_trace saw_put_trace
Proof
  simp[ird_exact_def,saw_get_trace_def,saw_put_trace_def,
       REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact saw_query_exact)]
QED

(* An attenuation can fail after looking at its parent. Its tag retains the
   trace even for a failure; a malformed service request has its own [0]. *)
Definition saw_reply_def:
  saw_reply (SOME rows) trace = 1n::(svw_put_rows rows ++ saw_put_trace trace) /\
  saw_reply NONE trace = 2n::saw_put_trace trace
End
Definition saw_get_reply_def:
  saw_get_reply (tag::xs) =
    (if tag = 1 then
       OPTION_MAP (λ((rows,trace),rest). ((SOME rows,trace),rest))
         (ird_pair svw_get_rows saw_get_trace xs)
     else if tag = 2 then
       OPTION_MAP (λ(trace,rest). ((NONE,trace),rest)) (saw_get_trace xs)
     else NONE) /\
  saw_get_reply [] = NONE
End

val fields_exact = MATCH_MP ird_pair_exact (CONJ svw_rows_exact saw_trace_exact);

Theorem saw_reply_prefix_exact:
  saw_get_reply xs = SOME ((child,trace),rest) <=> xs = saw_reply child trace ++ rest
Proof
  Cases_on `xs` >> Cases_on `child` >> simp[saw_reply_def,saw_get_reply_def] >>
  Cases_on `h = 1` >> Cases_on `h = 2` >>
  gvs[OPTION_MAP_EQ_SOME,EXISTS_PROD,REWRITE_RULE [ird_exact_def] fields_exact,
      REWRITE_RULE [ird_exact_def] saw_trace_exact,iwr_pair_def]
QED

Definition saw_decode_reply_def:
  saw_decode_reply xs =
    case saw_get_reply xs of SOME (result,[]) => SOME result | _ => NONE
End

Theorem saw_reply_exact:
  saw_decode_reply xs = SOME (child,trace) <=> xs = saw_reply child trace
Proof simp[saw_decode_reply_def,AllCaseEqs(),EXISTS_PROD,saw_reply_prefix_exact]
QED

Theorem saw_reply_injective:
  saw_reply c t = saw_reply d u <=> c = d /\ t = u
Proof metis_tac[saw_reply_exact,SOME_11,PAIR_EQ]
QED

Theorem saw_reply_nonempty:
  saw_reply c t <> []
Proof Cases_on `c` >> simp[saw_reply_def]
QED

Theorem saw_reply_not_refusal:
  saw_reply c t <> [0]
Proof Cases_on `c` >> simp[saw_reply_def]
QED

Theorem saw_reply_suffix:
  saw_decode_reply (saw_reply child trace ++ suffix) =
    if suffix = [] then SOME (child,trace) else NONE
Proof
  `saw_get_reply (saw_reply child trace ++ suffix) = SOME ((child,trace),suffix)`
    by simp[saw_reply_prefix_exact] >>
  Cases_on `suffix` >> gvs[saw_decode_reply_def]
QED

Theorem saw_wire_examples:
  saw_decode_reply [1;0;0] = SOME (SOME [],[]) /\
  saw_decode_reply [2;1;1;7;0] = SOME (NONE,[SDMember 7]) /\
  saw_decode_reply [2;1;1;7;1] = NONE /\
  saw_decode_reply [2;2;1;7;0] = NONE /\
  saw_decode_reply [0] = NONE
Proof EVAL_TAC
QED
