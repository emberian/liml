Theory interactionResidentReplayWire
Ancestors
  interactionResidentReplay interactionResidentCodec interactionResidentWords
  interactionResidentProtocolCodec interactionResidentProtocol
  interactionResidentParts interactionResident list pair option

(* The approving cut names both the source control and the complete message.
   This preserves distinctions between equal-looking offers at different PCs. *)
Definition rrx_approved_def:
  rrx_approved ws = ird_pair ird_word ird_msg ws
End

Definition rrx_reason_def:
  rrx_reason RRTImage = 0n /\ rrx_reason RRTOffer = 1 /\
  rrx_reason RRTPermission = 2 /\ rrx_reason RRTTransition = 3
End

Definition rrx_result_def:
  rrx_result (RRTDone pc) = [1n;pc] /\
  rrx_result (RRTStop i pc fault) = [0;i;pc;rrx_reason fault]
End

Triviality rrx_result_not_nil:
  !result. rrx_result result <> []
Proof Cases >> simp[rrx_result_def]
QED

Triviality rrx_reason_injective:
  !l r. rrx_reason l = rrx_reason r <=> l = r
Proof Cases >> Cases >> simp[rrx_reason_def]
QED

Theorem rrx_result_injective:
  !l r. rrx_result l = rrx_result r <=> l = r
Proof Cases >> Cases >> simp[rrx_result_def,rrx_reason_injective]
QED

Definition rrx_replay_words_def:
  rrx_replay_words entry ws =
    rrc_whole (ird_pair ird_code (ird_list ird_msg))
      (λ(code,tape). rrx_result (rrt_replay code entry tape)) ws
End

Definition rrx_audit_words_def:
  rrx_audit_words entry ws =
    rrc_whole (ird_pair ird_code (ird_pair (ird_list rrx_approved) (ird_list ird_msg)))
      (λ(code,allowed,tape). rrx_result (rrt_audit code entry allowed tape)) ws
End

(* The input certificate can come from an untrusted graph search. A decoded
   relation that fails closure has its own answer, distinct from bad framing,
   an invalid private machine or a starting cut outside either table. *)
Definition rrx_cert_result_def:
  rrx_cert_result pc world (code,pub,rel) =
    if rr_valid code /\ pc < LENGTH code /\ world < LENGTH pub then
      if rrp_cert code pub rel pc world then [1n] else [0]
    else []
End

Definition rrx_cert_words_def:
  rrx_cert_words pc world words =
    rrc_whole (ird_pair ird_code (ird_pair rrpc_get rrpc_get_cert))
      (rrx_cert_result pc world) words
End

Definition rrx_wire_def:
  rrx_wire [] = rrc_wire [] /\
  rrx_wire (opcode::rest) =
    if opcode = 5 then (case rest of [] => [] | entry::ws => rrx_replay_words entry ws)
    else if opcode = 6 then (case rest of [] => [] | entry::ws => rrx_audit_words entry ws)
    else if opcode = 7 then
      (case rest of pc::world::ws => rrx_cert_words pc world ws | _ => [])
    else rrc_wire (opcode::rest)
End

Theorem rrx_base:
  rrx_wire [] = rrc_wire [] /\
  (!opcode ws. opcode <> 5 /\ opcode <> 6 /\ opcode <> 7 ==>
     rrx_wire (opcode::ws) = rrc_wire (opcode::ws)) /\
  rrx_wire [0] = [18;1] /\ rrx_wire [5] = [] /\ rrx_wire [6] = [] /\
  rrx_wire [7] = [] /\ !pc. rrx_wire [7;pc] = []
Proof simp[rrx_wire_def,rrc_wire_def]
QED

Triviality rrx_approved_exact:
  ird_exact rrx_approved (iwr_pair iwr_word iwr_msg)
Proof
  `rrx_approved = ird_pair ird_word ird_msg` by simp[FUN_EQ_THM,rrx_approved_def] >>
  simp[ird_pair_exact,ird_word_exact,ird_msg_exact]
QED

val rrx_pair_exact = fn l => fn r => MATCH_MP ird_pair_exact (CONJ l r);
val rrx_tape_codec = MATCH_MP ird_list_exact ird_msg_exact;
val rrx_allow_codec = MATCH_MP ird_list_exact rrx_approved_exact;
val rrx_replay_codec = rrx_pair_exact ird_code_exact rrx_tape_codec;
val rrx_audit_codec = rrx_pair_exact ird_code_exact (rrx_pair_exact rrx_allow_codec rrx_tape_codec);

Theorem rrx_replay_round:
  rrx_wire (5::entry::(iwr_code code ++ iwr_list iwr_msg tape)) =
    rrx_result (rrt_replay code entry tape)
Proof
  `iwr_code code ++ iwr_list iwr_msg tape =
   iwr_pair iwr_code (iwr_list iwr_msg) (code,tape)` by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[rrx_wire_def,rrx_replay_words_def,MATCH_MP rrc_whole_round rrx_replay_codec]
QED

Theorem rrx_audit_round:
  rrx_wire (6::entry::(iwr_code code ++
    (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape))) =
    rrx_result (rrt_audit code entry allowed tape)
Proof
  `iwr_code code ++ (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape) =
   iwr_pair iwr_code (iwr_pair (iwr_list (iwr_pair iwr_word iwr_msg)) (iwr_list iwr_msg))
      (code,allowed,tape)` by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[rrx_wire_def,rrx_audit_words_def,MATCH_MP rrc_whole_round rrx_audit_codec]
QED

Theorem rrx_replay_exact:
  rrx_wire (5::entry::ws) = tag::out <=>
    ?code tape. ws = iwr_code code ++ iwr_list iwr_msg tape /\
      rrx_result (rrt_replay code entry tape) = tag::out
Proof
  simp[rrx_wire_def,rrx_replay_words_def,MATCH_MP rrc_whole_exact rrx_replay_codec,EXISTS_PROD,iwr_pair_def]
QED

Theorem rrx_audit_exact:
  rrx_wire (6::entry::ws) = tag::out <=>
    ?code allowed tape. ws = iwr_code code ++
      (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape) /\
      rrx_result (rrt_audit code entry allowed tape) = tag::out
Proof
  simp[rrx_wire_def,rrx_audit_words_def,MATCH_MP rrc_whole_exact rrx_audit_codec,EXISTS_PROD,iwr_pair_def]
QED

Theorem rrx_replay_malformed:
  rrx_wire (5::entry::ws) = [] <=> ~?code tape. ws = iwr_code code ++ iwr_list iwr_msg tape
Proof
  eq_tac >- (strip_tac >> strip_tac >> gvs[rrx_replay_round,rrx_result_not_nil]) >>
  strip_tac >> Cases_on `rrx_wire (5::entry::ws)` >> simp[] >>
  qpat_x_assum `rrx_wire _ = _::_` (strip_assume_tac o REWRITE_RULE[rrx_replay_exact]) >>
  metis_tac[]
QED

Theorem rrx_audit_malformed:
  rrx_wire (6::entry::ws) = [] <=> ~?code allowed tape. ws = iwr_code code ++
    (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape)
Proof
  eq_tac >- (strip_tac >> strip_tac >> gvs[rrx_audit_round,rrx_result_not_nil,Excl "APPEND_ASSOC"]) >>
  strip_tac >> Cases_on `rrx_wire (6::entry::ws)` >> simp[] >>
  qpat_x_assum `rrx_wire _ = _::_` (strip_assume_tac o REWRITE_RULE[rrx_audit_exact]) >>
  metis_tac[]
QED


(* Even one word after an otherwise complete journal fails framing. *)
Triviality rrx_whole_trailing:
  ird_exact get put /\ extra <> [] ==> rrc_whole get run (put v ++ extra) = []
Proof
  rw[ird_exact_def] >> `get (put v ++ extra) = SOME (v,extra)` by metis_tac[] >>
  simp[rrc_whole_def,NULL_EQ]
QED

Theorem rrx_replay_trailing:
  extra <> [] ==> rrx_wire
    (5::entry::((iwr_code code ++ iwr_list iwr_msg tape) ++ extra)) = []
Proof
  strip_tac >>
  `iwr_code code ++ iwr_list iwr_msg tape =
   iwr_pair iwr_code (iwr_list iwr_msg) (code,tape)` by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[rrx_wire_def,rrx_replay_words_def,rrx_whole_trailing,rrx_replay_codec]
QED

Theorem rrx_audit_trailing:
  extra <> [] ==> rrx_wire
    (6::entry::((iwr_code code ++
      (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape)) ++ extra)) = []
Proof
  strip_tac >>
  `iwr_code code ++ (iwr_list (iwr_pair iwr_word iwr_msg) allowed ++ iwr_list iwr_msg tape) =
   iwr_pair iwr_code (iwr_pair (iwr_list (iwr_pair iwr_word iwr_msg)) (iwr_list iwr_msg))
      (code,allowed,tape)` by simp[iwr_pair_def] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  simp[rrx_wire_def,rrx_audit_words_def,rrx_whole_trailing,rrx_audit_codec]
QED

Triviality rrx_cert_parse:
  ird_pair ird_code (ird_pair rrpc_get rrpc_get_cert) xs = SOME ((c,pub,rel),tail) <=>
  rrpc_valid pub /\ xs = iwr_code c ++ (rrpc_put pub ++ (rrpc_put_cert rel ++ tail))
Proof
  simp[ird_pair_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE[ird_exact_def] ird_code_exact,rrpc_get_exact,
       REWRITE_RULE[ird_exact_def] rrpc_get_cert_exact] >> metis_tac[APPEND_ASSOC]
QED

Triviality rrx_cert_dispatch:
  rrx_wire (7::pc::w::xs) = rrc_whole
    (ird_pair ird_code (ird_pair rrpc_get rrpc_get_cert)) (rrx_cert_result pc w) xs
Proof simp[rrx_wire_def,rrx_cert_words_def]
QED

Theorem rrx_cert_round:
  rrpc_valid pub ==>
  rrx_wire (7::pc::w::(iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel))) =
    rrx_cert_result pc w (c,pub,rel)
Proof
  strip_tac >>
  `ird_pair ird_code (ird_pair rrpc_get rrpc_get_cert)
    (iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel)) = SOME ((c,pub,rel),[])`
    by simp[rrx_cert_parse] >>
  pure_rewrite_tac[rrx_cert_dispatch,rrc_whole_def] >>
  qpat_x_assum `ird_pair _ _ _ = SOME _` (fn th => pure_rewrite_tac[th]) >> simp[]
QED

Triviality rrx_cert_result_cons:
  rrx_cert_result pc w (c,pub,rel) = tag::out <=>
  rr_valid c /\ pc < LENGTH c /\ w < LENGTH pub /\
  tag = (if rrp_cert c pub rel pc w then 1 else 0) /\ out = []
Proof simp[rrx_cert_result_def] >> rw[] >> metis_tac[]
QED

(* No assumption on bytes coming from the proposer. This is also the
   inversion principle for a structurally well-formed negative certificate. *)
Theorem rrx_cert_exact:
  rrx_wire (7::pc::w::xs) = tag::out <=>
    ?c pub rel. rrpc_valid pub /\ xs = iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel) /\
      rr_valid c /\ pc < LENGTH c /\ w < LENGTH pub /\
      tag = (if rrp_cert c pub rel pc w then 1 else 0) /\ out = []
Proof
  simp[rrx_wire_def,rrx_cert_words_def,rrc_whole_def,AllCaseEqs(),EXISTS_PROD,
       NULL_EQ,rrx_cert_result_cons,rrx_cert_parse] >> metis_tac[]
QED

Theorem rrx_cert_malformed:
  rrx_wire (7::pc::w::xs) = [] <=>
   ~?c pub rel. rrpc_valid pub /\ xs = iwr_code c ++ (rrpc_put pub ++ rrpc_put_cert rel) /\
     rr_valid c /\ pc < LENGTH c /\ w < LENGTH pub
Proof
  eq_tac
  >- (rpt strip_tac >> gvs[rrx_cert_round,rrx_cert_result_def,Excl "APPEND_ASSOC"] >>
      BasicProvers.every_case_tac >> gvs[]) >>
  strip_tac >> Cases_on `rrx_wire (7::pc::w::xs)` >> simp[] >>
  qpat_x_assum `rrx_wire _ = _::_` (strip_assume_tac o REWRITE_RULE[rrx_cert_exact]) >> metis_tac[]
QED
