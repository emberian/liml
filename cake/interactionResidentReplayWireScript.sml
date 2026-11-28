Theory interactionResidentReplayWire
Ancestors
  interactionResidentReplay interactionResidentCodec interactionResidentWords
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

Definition rrx_wire_def:
  rrx_wire [] = rrc_wire [] /\
  rrx_wire (opcode::rest) =
    if opcode = 5 then (case rest of [] => [] | entry::ws => rrx_replay_words entry ws)
    else if opcode = 6 then (case rest of [] => [] | entry::ws => rrx_audit_words entry ws)
    else rrc_wire (opcode::rest)
End

Theorem rrx_base:
  rrx_wire [] = rrc_wire [] /\
  (!opcode ws. opcode <> 5 /\ opcode <> 6 ==> rrx_wire (opcode::ws) = rrc_wire (opcode::ws)) /\
  rrx_wire [0] = [18;1] /\ rrx_wire [5] = [] /\ rrx_wire [6] = []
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
