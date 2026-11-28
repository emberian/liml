Theory observationPlanExecution
Ancestors observationPlanTranslation observationPlanWire observationPlanFrames observationPlanNodeCodec observationPlanOptimality
          observationPlanCheck observationPlanLower sectionRouteStrategy interactionResidentParts
          interactionResidentWords rich_list ml_translator
Libs preamble

val exact = [opp_returns_exact,opp_wire_def];
Theorem opp_native_framing:
  out <> [] ==>
  (AppReturns (LIST_TYPE NUM (tag::input)) opp_wire_v (LIST_TYPE NUM out) <=>
   opp_received opl_check opl_check_partial tag input out)
Proof simp(exact @ [opp_dispatch_result])
QED

Theorem opp_native_upper:
  AppReturns (LIST_TYPE NUM (1::opp_put_upper opp_put_nodes (n,rows,nodes,root,depth))) opp_wire_v
    (LIST_TYPE NUM (1::iwr_list (iwr_pair iwr_word iwr_word) report)) <=>
  op_report n rows nodes root depth = SOME report
Proof simp(exact @ [opp_packet_upper,opp_upper_semantics])
QED

Theorem opp_native_lower:
  AppReturns (LIST_TYPE NUM (2::opp_put_lower (n,rows,depth,cert))) opp_wire_v
    (LIST_TYPE NUM ([1])) <=>
  opl_check n rows depth cert
Proof simp(exact @ [opp_packet_lower,opp_bound_def]) >> rw[]
QED

Theorem opp_native_world:
  AppReturns (LIST_TYPE NUM (3::iwr_pair (opp_put_upper opp_put_nodes) iwr_word ((n,rows,nodes,root,depth),v))) opp_wire_v
    (LIST_TYPE NUM (1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace)) <=>
  v < LENGTH rows /\ op_check n rows nodes root depth /\ op_run nodes root v = SOME (leaf,trace)
Proof simp(exact @ [opp_packet_world,opp_world_semantics])
QED

Theorem opp_native_partial:
  AppReturns (LIST_TYPE NUM (4::opp_put_partial opp_put_nodes (n,rows,present,nodes,root,depth))) opp_wire_v
    (LIST_TYPE NUM (1::iwr_list (iwr_pair iwr_word iwr_word) report)) <=>
  op_report_partial n rows present nodes root depth = SOME report
Proof simp(exact @ [opp_packet_partial,opp_partial_semantics])
QED

Theorem opp_native_partial_lower:
  AppReturns (LIST_TYPE NUM (5::opp_put_partial_lower (n,rows,present,depth,cert))) opp_wire_v
    (LIST_TYPE NUM ([1])) <=>
  opl_check_partial n rows present depth cert
Proof simp(exact @ [opp_packet_partial_lower,opp_partial_bound_def]) >> rw[]
QED

Theorem opp_native_partial_world:
  AppReturns (LIST_TYPE NUM (6::iwr_pair (opp_put_partial opp_put_nodes) iwr_word ((n,rows,present,nodes,root,depth),v))) opp_wire_v
    (LIST_TYPE NUM (1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace)) <=>
  MEM v present /\ IS_SOME (op_report_partial n rows present nodes root depth) /\
  op_run nodes root v = SOME (leaf,trace)
Proof simp(exact @ [opp_packet_partial_world,opp_partial_world_semantics])
QED

(* Changing the unobserved coordinates does not change any reported
   read. The reverse implication recovers every bit that this run read. *)
Theorem opp_native_trace_frame:
  AppReturns (LIST_TYPE NUM
    (6::iwr_pair (opp_put_partial opp_put_nodes) iwr_word ((n,rows,present,nodes,root,depth),w)))
    opp_wire_v (LIST_TYPE NUM (1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace)) ==>
  (AppReturns (LIST_TYPE NUM
    (6::iwr_pair (opp_put_partial opp_put_nodes) iwr_word ((n,rows,present,nodes,root,depth),v)))
    opp_wire_v (LIST_TYPE NUM (1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace)) <=>
    MEM v present /\ op_agree trace v)
Proof simp[opp_native_partial_world] >> metis_tac[op_run_frame_iff]
QED

Theorem opp_native_report_row:
  AppReturns (LIST_TYPE NUM (4::opp_put_partial opp_put_nodes (n,rows,present,nodes,root,depth)))
    opp_wire_v (LIST_TYPE NUM (1::iwr_list (iwr_pair iwr_word iwr_word) report)) /\
  oEL i present = SOME w ==>
  ?leaf trace. oEL i report = SOME (leaf,LENGTH trace) /\ LENGTH trace <= depth /\
    AppReturns (LIST_TYPE NUM
      (6::iwr_pair (opp_put_partial opp_put_nodes) iwr_word ((n,rows,present,nodes,root,depth),w)))
      opp_wire_v (LIST_TYPE NUM (1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace))
Proof
  PURE_REWRITE_TAC [opp_native_partial,opp_native_partial_world] >> strip_tac >>
  drule_all op_report_at >> strip_tac >>
  `MEM w present` by metis_tac[MEM_EL,oEL_EQ_EL] >>
  qexistsl_tac [`leaf`,`trace`] >> simp[]
QED

(* For a plan and an obstruction independently accepted by the byte
   closure, every observed run costs at most d, while every winning
   deterministic observation strategy has worst-case budget at least d. *)
Theorem opp_native_depth_bounds:
  AppReturns (LIST_TYPE NUM (4::opp_put_partial opp_put_nodes (n,rows,present,nodes,root,d)))
    opp_wire_v (LIST_TYPE NUM (1::iwr_list (iwr_pair iwr_word iwr_word) report)) /\
  AppReturns (LIST_TYPE NUM (5::opp_put_partial_lower (n,rows,present,d,cert)))
    opp_wire_v (LIST_TYPE NUM [1]) ==>
  (!i w. oEL i present = SOME w ==>
     ?leaf trace. op_run nodes root w = SOME (leaf,trace) /\ LENGTH trace <= d) /\
  (!j answers tree. srs_wins j op_bit (opl_legal rows) (COUNT_LIST n) answers present tree ==> d <= j)
Proof
  PURE_REWRITE_TAC [opp_native_partial,opp_native_partial_lower] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> drule_all op_report_at >> metis_tac[]) >>
  metis_tac[opl_partial_lower]
QED

(* Completeness at the application boundary. After a positive upper report,
   some byte-encoded lower certificate returns success exactly at the minimax
   cost. Refusal is answer zero; each admitted rank r is represented by SUC r. *)
Theorem opp_native_optimal_exact:
  AppReturns (LIST_TYPE NUM (4::opp_put_partial opp_put_nodes (n,rows,present,nodes,root,d)))
    opp_wire_v (LIST_TYPE NUM (1::iwr_list (iwr_pair iwr_word iwr_word) report)) ==>
  ((?cert. AppReturns (LIST_TYPE NUM (5::opp_put_partial_lower (n,rows,present,d,cert)))
       opp_wire_v (LIST_TYPE NUM [1])) <=>
   srs_cost op_bit (opl_legal rows) (COUNT_LIST n) (0::MAP SUC (FLAT rows)) present = SOME d)
Proof PURE_REWRITE_TAC [opp_native_partial,opp_native_partial_lower] >> metis_tac[opo_partial_certificate_exact]
QED
