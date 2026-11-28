Theory interactionResidentCodec
Ancestors interactionResidentWords interactionResidentParts interactionResident
          list option pair arithmetic

(* Repeated products number states in source-major order. A fresh wire
   starts at its private zero while the source may start at any valid PC. *)
Definition rrc_entry_def:
  rrc_entry pc [] = pc /\
  rrc_entry pc (wire::stack) = rrc_entry (pc * LENGTH wire) stack
End

Definition rrc_load_def:
  rrc_load pc (code,stack) =
    if pc < LENGTH code then
      (case rr_install code stack of NONE => []
       | SOME mounted => 1 :: rrc_entry pc stack :: iwr_code mounted)
    else []
End

Definition rrc_show_def:
  rrc_show pc code =
    if rr_valid code then
      (case rr_offer code pc of NONE => [] | SOME p => 1 :: iwr_port p)
    else []
End

Definition rrc_step_def:
  rrc_step pc (code,msg) =
    if rr_valid code then
      (case rr_advance code pc msg of NONE => [] | SOME dest =>
       case rr_offer code dest of NONE => [] | SOME p => 1 :: dest :: iwr_port p)
    else []
End

Definition rrc_join_def:
  rrc_join (inner,outer) = 1 :: iwr_stack (inner ++ outer)
End

(* An opcode consumes exactly one request. A canonical prefix with
   trailing data cannot smuggle a second request into the first. *)
Definition rrc_whole_def:
  rrc_whole get run ws =
    case get ws of NONE => [] | SOME (v,tail) => if NULL tail then run v else []
End

Definition rrc_wire_def:
  rrc_wire [] = [] /\
  rrc_wire (opn::args) =
    if opn = 0n then (if NULL args then [18;1] else [])
    else if opn = 4 then rrc_whole (ird_pair ird_stack ird_stack) rrc_join args
    else case args of [] => [] | pc::ws =>
      if opn = 1 then rrc_whole (ird_pair ird_code ird_stack) (rrc_load pc) ws
      else if opn = 2 then rrc_whole ird_code (rrc_show pc) ws
      else if opn = 3 then rrc_whole (ird_pair ird_code ird_msg) (rrc_step pc) ws
      else []
End

Theorem rrc_whole_exact:
  ird_exact get put ==> (rrc_whole get run ws = tag::out <=>
    ?v. ws = put v /\ run v = tag::out)
Proof
  simp[ird_exact_def,rrc_whole_def,AllCaseEqs(),EXISTS_PROD,NULL_EQ] >>
  metis_tac[APPEND_NIL]
QED

Theorem rrc_whole_round:
  ird_exact get put ==> rrc_whole get run (put v) = run v
Proof
  strip_tac >> `get (put v) = SOME (v,[])` by metis_tac[ird_exact_def,APPEND_NIL] >>
  simp[rrc_whole_def]
QED

(* These characterizations run in both directions for arbitrary input
   words and nonempty results, covering malformed, stale, and overlong
   packets together with successful reification. *)
Theorem rrc_load_exact:
  rrc_wire (1::pc::ws) = tag::out <=>
  ?code stack mounted. ws = iwr_code code ++ iwr_stack stack /\
    pc < LENGTH code /\ rr_install code stack = SOME mounted /\
    tag = 1 /\ out = rrc_entry pc stack :: iwr_code mounted
Proof
  simp[rrc_wire_def,MATCH_MP rrc_whole_exact
     (MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_stack_exact)),
     EXISTS_PROD,iwr_pair_def,rrc_load_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem rrc_show_exact:
  rrc_wire (2::pc::ws) = tag::out <=>
  ?code p. ws = iwr_code code /\ rr_valid code /\ rr_offer code pc = SOME p /\
    tag = 1 /\ out = iwr_port p
Proof
  simp[rrc_wire_def,MATCH_MP rrc_whole_exact ird_code_exact,
       rrc_show_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem rrc_step_exact:
  rrc_wire (3::pc::ws) = tag::out <=>
  ?code msg dest p. ws = iwr_code code ++ iwr_msg msg /\ rr_valid code /\
    rr_advance code pc msg = SOME dest /\ rr_offer code dest = SOME p /\
    tag = 1 /\ out = dest :: iwr_port p
Proof
  simp[rrc_wire_def,MATCH_MP rrc_whole_exact
     (MATCH_MP ird_pair_exact (CONJ ird_code_exact ird_msg_exact)),
     EXISTS_PROD,iwr_pair_def,rrc_step_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem rrc_join_exact:
  rrc_wire (4::ws) = tag::out <=>
  ?inner outer. ws = iwr_stack inner ++ iwr_stack outer /\
    tag = 1 /\ out = iwr_stack (inner ++ outer)
Proof
  simp[rrc_wire_def,MATCH_MP rrc_whole_exact
     (MATCH_MP ird_pair_exact (CONJ ird_stack_exact ird_stack_exact)),
     EXISTS_PROD,iwr_pair_def,rrc_join_def] >> metis_tac[]
QED
