Theory chartSafetyWire
Ancestors chartSafetyFrames chartSafetyArena chartSafetyGame chartSafetyCertificate interactionResidentParts chartSafetyFixpoint list pair

Definition csw_action_def:
  csw_action (consent,targets) = CGMove consent targets
End
Definition csw_node_def:
  csw_node (kind,safe,moves) = CGNode kind safe (MAP csw_action moves)
End
Definition csw_edge_def:
  csw_edge (src,dst,perm) = CGEdge src dst perm
End
Definition csw_solve_def:
  csw_solve states charts =
    case cg_solution (MAP csw_node states) (MAP (MAP csw_edge) charts) of
      NONE => [] | SOME cert => 1n::csw_put_cert cert
End
Definition csw_check_def:
  csw_check states charts (wins,policy,ranks) =
    cg_check (MAP csw_node states) (MAP (MAP csw_edge) charts) wins policy ranks
End
Definition csw_local_def:
  csw_local states charts (wins,policy,ranks) =
    cgc_verify (MAP csw_node states) (MAP (MAP csw_edge) charts) wins policy ranks
End
Definition csw_local_packet_def:
  csw_local_packet states charts cert =
    3n :: (csw_put_states states ++ csw_put_charts charts ++ csw_put_cert cert)
End
Definition csw_wire_def:
  csw_wire [] = [] /\
  csw_wire (opn::body) =
    if opn = 3n then csw_dispatch csw_solve csw_local (2::body)
    else csw_dispatch csw_solve csw_check (opn::body)
End
Theorem csw_solve_exact:
  csw_wire (csw_packet states charts) =
  case cg_solution (MAP csw_node states) (MAP (MAP csw_edge) charts) of
    NONE => [] | SOME cert => 1n::csw_put_cert cert
Proof
  `csw_wire (csw_packet states charts) = csw_dispatch csw_solve csw_check (csw_packet states charts)`
    by simp[csw_wire_def,csw_packet_def] >>
  simp[csw_dispatch_packet,csw_solve_def]
QED
Theorem csw_check_exact:
  csw_wire (csw_check_packet states charts (wins,policy,ranks)) =
  [if cg_check (MAP csw_node states) (MAP (MAP csw_edge) charts) wins policy ranks then 1n else 0]
Proof
  `csw_wire (csw_check_packet states charts (wins,policy,ranks)) =
   csw_dispatch csw_solve csw_check (csw_check_packet states charts (wins,policy,ranks))`
    by simp[csw_wire_def,csw_check_packet_def] >>
  simp[csw_dispatch_check_packet,csw_check_def]
QED

Theorem csw_local_exact:
  csw_wire (csw_local_packet states charts (wins,policy,ranks)) =
  [if cgc_verify (MAP csw_node states) (MAP (MAP csw_edge) charts) wins policy ranks then 1n else 0]
Proof
  `csw_wire (csw_local_packet states charts (wins,policy,ranks)) =
   csw_dispatch csw_solve csw_local (csw_check_packet states charts (wins,policy,ranks))`
    by simp[csw_wire_def,csw_local_packet_def,csw_check_packet_def] >>
  simp[csw_dispatch_check_packet,csw_local_def]
QED

(* An arbitrary accepted frame determines a parsed certificate with no trailing
   data. This guards the same theorem boundary as a network-supplied audit. *)
Theorem csw_local_accepted_iff:
  csw_wire (3n::body) = [1] <=>
  ?states charts wins policy ranks.
    3n::body = csw_local_packet states charts (wins,policy,ranks) /\
    cgc_verify (MAP csw_node states) (MAP (MAP csw_edge) charts) wins policy ranks
Proof
  eq_tac >> strip_tac
  >- (fs[csw_wire_def,csw_dispatch_def,AllCaseEqs(),EXISTS_PROD,
         REWRITE_RULE [ird_exact_def] csw_args_exact,
         REWRITE_RULE [ird_exact_def] csw_cert_exact,iwr_pair_def,csw_local_def] >>
      gvs[csw_local_packet_def] >> metis_tac[APPEND_ASSOC]) >>
  metis_tac[csw_local_exact]
QED

Theorem csw_accepted_region:
  csw_wire (csw_local_packet states charts (wins,policy,ranks)) = [1] ==>
  (MEM s wins <=> MEM s (cs_solve (cg_reduce (MAP csw_node states) (MAP (MAP csw_edge) charts))))
Proof rw[csw_local_exact] >> fs[] >> metis_tac[cgc_verify_region]
QED
