Theory observationPlanWire
Ancestors observationPlanFrames observationPlanNodeCodec observationPlanCheck
          interactionResidentWords interactionResidentParts list pair option

Definition opp_upper_def:
  opp_upper (n,rows,nodes,root,depth) = opp_report (op_report n rows nodes root depth)
End
Definition opp_partial_def:
  opp_partial (n,rows,present,nodes,root,depth) =
    opp_report (op_report_partial n rows present nodes root depth)
End
Definition opp_world_def:
  opp_world ((n,rows,nodes,root,depth),v) =
    if v < LENGTH rows /\ op_check n rows nodes root depth
    then opp_trace (op_run nodes root v) else [0n]
End
Definition opp_partial_world_def:
  opp_partial_world ((n,rows,present,nodes,root,depth),v) =
    if MEM v present /\ IS_SOME (op_report_partial n rows present nodes root depth)
    then opp_trace (op_run nodes root v) else [0n]
End
Definition opp_bound_def:
  opp_bound check (n,rows,depth,cert) : num list = [if check n rows depth cert then 1 else 0]
End
Definition opp_partial_bound_def:
  opp_partial_bound check (n,rows,present,depth,cert) : num list =
    [if check n rows present depth cert then 1 else 0]
End

Definition opp_dispatch_def:
  opp_dispatch lower bound [] = [] /\
  opp_dispatch lower bound (tag::ws) =
    if tag = 0n then (if NULL ws then [42;1] else []) else
    if tag = 1 then opp_request (opp_get_upper opp_get_nodes) opp_upper ws else
    if tag = 2 then opp_request opp_get_lower (opp_bound lower) ws else
    if tag = 3 then opp_request (ird_pair (opp_get_upper opp_get_nodes) ird_word) opp_world ws else
    if tag = 4 then opp_request (opp_get_partial opp_get_nodes) opp_partial ws else
    if tag = 5 then opp_request opp_get_partial_lower (opp_partial_bound bound) ws else
    if tag = 6 then opp_request (ird_pair (opp_get_partial opp_get_nodes) ird_word) opp_partial_world ws else []
End

(* The encoders appear on the right of this characterization. Every nonempty
   native response identifies a complete canonical packet, including refusals. *)
Definition opp_received_def:
  opp_received lower bound tag ws out <=>
    if tag = 0n then ws = [] /\ out = [42;1] else
    if tag = 1 then (?q. ws = (opp_put_upper opp_put_nodes) q /\ opp_upper q = out) else
    if tag = 2 then (?q. ws = opp_put_lower q /\ (opp_bound lower) q = out) else
    if tag = 3 then (?q. ws = (iwr_pair (opp_put_upper opp_put_nodes) iwr_word) q /\ opp_world q = out) else
    if tag = 4 then (?q. ws = (opp_put_partial opp_put_nodes) q /\ opp_partial q = out) else
    if tag = 5 then (?q. ws = opp_put_partial_lower q /\ (opp_partial_bound bound) q = out) else
    if tag = 6 then (?q. ws = (iwr_pair (opp_put_partial opp_put_nodes) iwr_word) q /\ opp_partial_world q = out) else F
End

val codecs = [
  MATCH_MP opp_upper_exact opp_nodes_exact,
  opp_lower_exact,
  MATCH_MP ird_pair_exact (CONJ (MATCH_MP opp_upper_exact opp_nodes_exact) ird_word_exact),
  MATCH_MP opp_partial_exact opp_nodes_exact,
  opp_partial_lower_exact,
  MATCH_MP ird_pair_exact (CONJ (MATCH_MP opp_partial_exact opp_nodes_exact) ird_word_exact)
];

Theorem opp_dispatch_result:
  out <> [] ==> (opp_dispatch lower bound (tag::ws) = out <=> opp_received lower bound tag ws out)
Proof
  strip_tac >> simp[opp_dispatch_def,opp_received_def] >> rw[] >>
  gvs([NULL_EQ,opp_request_result] @ codecs) >> irule opp_request_result >> simp codecs
QED

Theorem opp_packet_upper:
  opp_dispatch lower bound (1 :: (opp_put_upper opp_put_nodes) q) = opp_upper q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_packet_lower:
  opp_dispatch lower bound (2 :: opp_put_lower q) = (opp_bound lower) q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_packet_world:
  opp_dispatch lower bound (3 :: (iwr_pair (opp_put_upper opp_put_nodes) iwr_word) q) = opp_world q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_packet_partial:
  opp_dispatch lower bound (4 :: (opp_put_partial opp_put_nodes) q) = opp_partial q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_packet_partial_lower:
  opp_dispatch lower bound (5 :: opp_put_partial_lower q) = (opp_partial_bound bound) q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_packet_partial_world:
  opp_dispatch lower bound (6 :: (iwr_pair (opp_put_partial opp_put_nodes) iwr_word) q) = opp_partial_world q
Proof simp([opp_dispatch_def,opp_request_packet] @ codecs)
QED

Theorem opp_upper_semantics:
  opp_upper (n,rows,nodes,root,depth) = 1::iwr_list (iwr_pair iwr_word iwr_word) report <=>
    op_report n rows nodes root depth = SOME report
Proof simp[opp_upper_def,opp_report_readback]
QED
Theorem opp_partial_semantics:
  opp_partial (n,rows,present,nodes,root,depth) = 1::iwr_list (iwr_pair iwr_word iwr_word) report <=>
    op_report_partial n rows present nodes root depth = SOME report
Proof simp[opp_partial_def,opp_report_readback]
QED
Theorem opp_world_semantics:
  opp_world ((n,rows,nodes,root,depth),v) = 1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace <=>
    v < LENGTH rows /\ op_check n rows nodes root depth /\ op_run nodes root v = SOME (leaf,trace)
Proof rw[opp_world_def,opp_trace_readback] >> metis_tac[]
QED
Theorem opp_partial_world_semantics:
  opp_partial_world ((n,rows,present,nodes,root,depth),v) = 1::leaf::iwr_list (iwr_pair iwr_word iwr_bit) trace <=>
    MEM v present /\ IS_SOME (op_report_partial n rows present nodes root depth) /\
    op_run nodes root v = SOME (leaf,trace)
Proof
  PURE_REWRITE_TAC [opp_partial_world_def] >> IF_CASES_TAC >>
  ASM_REWRITE_TAC [opp_trace_readback] >> simp[] >>
  Cases_on `op_report_partial n rows present nodes root depth` >> gvs[]
QED
