Theory vatWire
Ancestors
  replyProtocolService liveVat vatTurns vatProgram residentExpr foliationClock fiberEvidence regraftGuard observerRepair
  commonWitness clockClass witnessFrames witnessTransport calculusWire requestConversionWire requestTransport requestTicketMove requestGrowthWire requestGrowth strategyWire strategySearch strategyAdmission dependentFrameService dependentFlightWords capsuleResult residentConvertedTyping natFrames list option
  conversionScriptWire residentChartService coordinateReadoutService fieldRegraftService holeFutureWire framedFuture

(* The socket host and the compiled worker share a tiny natural-list alphabet.
   Histories and trails preserve the order of the HOL datatypes. *)
Definition event_code_def:
  event_code Idle = 0n /\ event_code Swap = 1 /\ event_code Grow = 2
End

Definition addr_code_def:
  addr_code (Old Lhs) = 0n /\ addr_code (Old Rhs) = 1 /\ addr_code Arrival = 2
End

Definition read_event_def:
  read_event (n:num) =
    if n = 0 then SOME Idle else if n = 1 then SOME Swap else
    if n = 2 then SOME Grow else NONE
End

Definition read_addr_def:
  read_addr (n:num) =
    if n = 0 then SOME (Old Lhs) else if n = 1 then SOME (Old Rhs) else
    if n = 2 then SOME Arrival else NONE
End

Definition read_image_def:
  read_image (opn:num) (port:num) =
    if opn < 2 /\ port < 2 then
      SOME (Saved (if opn = 0 then Echo else Other)
                  (if port = 0 then Lhs else Rhs))
    else NONE
End

Definition read_codes_def:
  read_codes f [] = SOME [] /\
  read_codes f (x::xs) =
    case f x of
      NONE => NONE
    | SOME y => OPTION_MAP (CONS y) (read_codes f xs)
End

(* A separator is mandatory even when either side is empty. *)
Definition cut_field_def:
  cut_field [] = NONE /\
  cut_field (x::xs) =
    if x = 9n then SOME ([],xs)
    else
      case cut_field xs of
        NONE => NONE
      | SOME (front,back) => SOME (x::front,back)
End

Definition encode_receipt_def:
  encode_receipt (Receipt es trail) = MAP event_code es ++ 9n::MAP addr_code trail
End

Definition do_issue_def:
  do_issue image args =
    case args of
      [] => [2n]
    | a::es =>
        case (read_addr a, read_codes read_event es) of
          (SOME p,SOME run) =>
            (case issue run image p of
               NONE => [0] | SOME cert => 1::encode_receipt cert)
        | _ => [2]
End

Definition read_delivery_def:
  read_delivery args =
    case cut_field args of
      NONE => NONE
    | SOME (es,more) =>
        case cut_field more of
          NONE => NONE
        | SOME (rs,ts) =>
            case (read_codes read_event es, read_codes read_event rs,
                  read_codes read_addr ts) of
              (SOME expected,SOME actual,SOME trail) =>
                SOME (expected,Receipt actual trail)
            | _ => NONE
End

Definition encode_result_def:
  encode_result NONE = [0n] /\
  encode_result (SOME p) = [1;addr_code p]
End

Definition do_settle_def:
  do_settle image sealed args =
    case read_delivery args of
      NONE => [2n]
    | SOME (expected,cert) => encode_result (try_settle expected image cert sealed)
End

(* Programmable images reuse exactly the same receipt and phase check. Only a
   successful destination admission exposes its trail to the instruction VM. *)
Definition settle_program_def:
  settle_program image sealed code expected (Receipt actual trail) =
    if program_valid code then
      case try_settle expected image (Receipt actual trail) sealed of
        NONE => NONE
      | SOME unused => run_program code (anchor image) trail
    else NONE
End

Definition do_program_def:
  do_program image sealed args =
    case cut_field args of
      NONE => [2n]
    | SOME (code,delivery) =>
        case read_delivery delivery of
          NONE => [2]
        | SOME (expected,cert) =>
            encode_result (settle_program image sealed code expected cert)
End

Definition image_wire_def:
  image_wire (tokens:num list) =
    case tokens of
      cmd::opn::port::args =>
        (case read_image opn port of
           NONE => [2n]
         | SOME image =>
             if cmd = 0 then
               (case read_codes read_event args of
                  NONE => [2] | SOME run => 1::MAP addr_code (candidates run image))
             else if cmd = 1 then do_issue image args
             else if cmd = 2 then do_settle image F args
             else if cmd = 3 then do_settle image T args
             else if opn <> 0 then [2]
             else if cmd = 4 then (if program_valid args then [1] else [0])
             else if cmd = 5 then do_program image F args
             else if cmd = 6 then do_program image T args
             else [2])
    | _ => [2]
End

(* Every natural is available as a statement field and as a program literal.
   A fixed-width prefix frames a request or a statement without a sentinel. *)
Definition split_prefix_def:
  split_prefix 0 xs = SOME ([],xs) /\
  split_prefix (SUC n) [] = NONE /\
  split_prefix (SUC n) (x::xs) =
    case split_prefix n xs of
      NONE => NONE
    | SOME (front,back) => SOME (x::front,back)
End

Definition read_rows_def:
  read_rows 0 xs = SOME ([],xs) /\
  read_rows (SUC n) xs =
    case split_prefix 8 xs of
      NONE => NONE
    | SOME (row,more) =>
      case read_rows n more of
        NONE => NONE
      | SOME (rows,code) => SOME (row::rows,code)
End

Definition do_admit_row_def:
  do_admit_row args =
    case split_prefix 7 args of
      NONE => [2n]
    | SOME (question,row) => if admit_row question row then [1] else [0]
End

Definition do_eval_expr_def:
  do_eval_expr [] = [2n] /\
  do_eval_expr (count::args) =
    case read_rows count args of
      NONE => [2]
    | SOME (rows,code) =>
      case eval_expr rows code of NONE => [0] | SOME n => [1;n]
End

(* Clocks and evidence are framed by row counts; complete consumption matters
   because a shorter prefix can describe a different history or proof context. *)
Definition do_clock_def:
  do_clock args =
    case args of
      level::nv::ne::body =>
        (case take_pairs nv body of NONE => [2n]
         | SOME (ranks,rest) =>
           case take_pairs ne rest of NONE => [2]
           | SOME (edges,tail) =>
             if tail <> [] then [2]
             else if valid_clock ranks edges then 1::clock_cut level ranks
             else [0])
    | _ => [2]
End

Definition read_evidence_def:
  read_evidence args =
    case args of
      demand_count::fact_count::body =>
        (case take_rows 5 demand_count body of NONE => NONE
         | SOME (demands,rest) =>
           case take_rows 8 fact_count rest of NONE => NONE
           | SOME (facts,tail) =>
             if tail = [] then SOME (demands,facts) else NONE)
    | _ => NONE
End

Definition do_fiber_def:
  do_fiber args =
    case read_evidence args of NONE => [2n]
    | SOME (demands,facts) => 1::demand_mask demands facts
End

Definition do_regraft_def:
  do_regraft args =
    case args of
      [w;a;k;e;w';a';k';e';live;base;ver;ready] =>
        if live < 2 /\ ready < 2 then
          [1;regraft_decision [w;a;k;e] [w';a';k';e'] base ver
                  (live = 1) (ready = 1)]
        else [2n]
    | _ => [2]
End

Definition mask_ready_def:
  mask_ready mode bits =
    if mode = 0n then ~MEM 0n bits else MEM 1 bits
End

(* The transaction calls this gate with its current grant, version, actual
   demands and admitted evidence. No caller-supplied readiness bit is used. *)
Definition do_settlement_def:
  do_settlement args =
    case args of
      mode::w::a::k::e::w'::a'::k'::e'::live::base::ver::body =>
        if mode < 2 /\ live < 2 then
          (case read_evidence body of NONE => [2n]
           | SOME (demands,facts) =>
             let mask = demand_mask demands facts in
             1::regraft_decision [w;a;k;e] [w';a';k';e'] base ver
                   (live = 1) (mask_ready mode mask)::mask)
        else [2]
    | _ => [2]
End

Definition do_projection_def:
  do_projection anchor args =
    case args of
      kind::level::grp::nv::ne::nc::body =>
        if kind < 2 then
          (case take_pairs nv body of NONE => [2n]
           | SOME (ranks,rest) =>
             case take_pairs ne rest of NONE => [2]
             | SOME (edges,rows) =>
               case take_rows 7 nc rows of NONE => [2]
               | SOME (catalog,tail) =>
                 if tail <> [] then [2]
                 else case (case anchor of
                    NONE => view_members (kind = 1) level grp ranks edges catalog
                  | SOME id => clock_class id (kind = 1) level grp ranks edges catalog) of
                     NONE => [0] | SOME selected => 1::FLAT selected)
        else [2]
    | _ => [2]
End

Definition do_view_members_def:
  do_view_members args = do_projection NONE args
End

Definition do_clock_class_def:
  do_clock_class [] = [2n] /\
  do_clock_class (anchor::args) = do_projection (SOME anchor) args
End

(* Proof replay admits a certificate for a particular cut. The owner feeds
   that certified scope, its freshly read scope and the current class to
   this gate in its transaction. A nonempty class must accept the same w
   everywhere. A delayed proof may cite a genuinely different cut. *)
Definition do_common_witness_def:
  do_common_witness args =
    case args of
      w::ncert::nlive::body =>
        (case take_fields ncert body of NONE => [2n]
         | SOME (certified,after_cert) =>
           case take_fields nlive after_cert of NONE => [2]
           | SOME (current,after_live) =>
             case after_live of [] => [2]
             | n::encoded =>
               case take_cases n encoded of NONE => [2]
               | SOME (rows,tail) =>
                 if tail = [] then [1;common_decision current certified rows w]
                 else [2])
    | _ => [2]
End

(* A receipt covers one immutable (event id, acceptance table) contract
   for the proposed value. Each target row gets its own reuse bit. *)
Definition do_transport_def:
  do_transport args =
    case args of
      w::na::nt::body =>
        (case take_cases na body of NONE => [2n]
         | SOME (archive,rest) =>
           case take_cases nt rest of NONE => [2]
           | SOME (target,tail) =>
             if tail <> [] then [2]
             else if common_value archive w then 1 :: transport_mask archive target
             else [0])
    | _ => [2]
End

(* A transported partial strategy certifies every possible completion only
   when the current arena accepts its advertised commitments alone. *)
Definition do_policy_admission_def:
  do_policy_admission ws =
    case us_extension_parse ws of NONE => [2n] | SOME (row,t) => sa_admit row t
End

Definition vat_wire_def:
  vat_wire (tokens:num list) =
    case tokens of
      [] => [2n]
    | cmd::args =>
        if cmd = 7 then do_admit_row args
        else if cmd = 8 then do_eval_expr args
        else if cmd = 9 then do_clock args
        else if cmd = 10 then do_fiber args
        else if cmd = 11 then do_regraft args
        else if cmd = 12 then do_settlement args
        else if cmd = 13 then do_view_members args
        else if cmd = 14 then do_common_witness args
        else if cmd = 15 then do_clock_class args
        else if cmd = 16 then do_transport args
        else if cmd = 17 then rc_check_wire args
        else if cmd = 18 then rc_inst_wire args
        else if cmd = 19 then rc_check_wire_with cv_decide args
        else if cmd = 20 then rc_inst_wire_with rc_run_inst args
        else if cmd = 21 then rq_wire_with rq_run args
        else if cmd = 22 then rq_wire_with rq_move args
        else if cmd = 23 then rg_wire_with rg_run args
        else if cmd = 24 then us_wire_with ss_solve args
        else if cmd = 25 then us_extend_wire_with ss_extend args
        else if cmd = 26 then do_policy_admission args
        else if cmd = 27 then oi_wire args
        else if cmd = 28 then df_wire_with df_serve args
        else if cmd = 29 then df_flight_with df_serve args
        else if cmd = 32 then rp_wire args
        else if cmd = 33 then csw_wire args
        else if cmd = 34 then dc_wire args
        else if cmd = 35 then dck_wire args
        else if cmd = 36 then frg_wire args
        else if cmd = 37 then hfw_wire args
        else if cmd = 38 then ff_wire args
        else image_wire tokens
End

Theorem wire_contextual_check:
  vat_wire (17::rc_check_packet fs G t A) = rc_answer (rc_decide fs G t A)
Proof
  simp[vat_wire_def,rc_check_packet_correct]
QED

Theorem wire_contextual_instantiate:
  vat_wire (18::rc_inst_packet fs D G args t A B) =
    rc_answer (rc_inst_check fs D G args t A B)
Proof
  simp[vat_wire_def,rc_inst_packet_correct]
QED

Theorem wire_contextual_conversion:
  vat_wire (19::rc_check_packet fs G t A) = rc_answer (cv_decide fs G t A)
Proof
  simp[vat_wire_def,rc_check_packet_with]
QED

Theorem wire_contextual_run:
  vat_wire (20::rc_inst_packet fs D G args t A B) = rc_run_inst fs D G args t A B
Proof
  simp[vat_wire_def,rc_inst_packet_with]
QED

Theorem wire_request_transport:
  vat_wire (21::rq_packet fs vals start prefix suffix lhs rhs warrant reply body B) =
    rq_run fs vals start prefix suffix lhs rhs warrant reply body B
Proof
  simp[vat_wire_def,rq_packet_with]
QED

Theorem wire_request_malformed:
  rq_parse args = NONE ==> vat_wire (21::args) = [2]
Proof
  simp[vat_wire_def,rq_wire_with_def]
QED

Theorem wire_request_move:
  vat_wire (22::rq_packet fs vals start prefix suffix lhs rhs warrant reply body B) =
    rq_move fs vals start prefix suffix lhs rhs warrant reply body B
Proof
  simp[vat_wire_def,rq_packet_with]
QED

Theorem wire_request_move_malformed:
  rq_parse args = NONE ==> vat_wire (22::args) = [2]
Proof
  simp[vat_wire_def,rq_wire_with_def]
QED

Theorem wire_request_growth:
  mode <= 2 ==>
  vat_wire (23::rg_packet mode sel old fresh donors seams fs vs s pre post l r w a B) =
    rg_run mode sel old fresh donors seams fs vs s pre post l r w a B
Proof simp[vat_wire_def,rg_packet_with]
QED

Theorem wire_request_growth_malformed:
  rg_parse args = NONE ==> vat_wire (23::args) = [2]
Proof simp[vat_wire_def,rg_wire_with_def]
QED

Theorem split_prefix_append:
  !front back. split_prefix (LENGTH front) (front ++ back) = SOME (front,back)
Proof
  Induct >> simp[split_prefix_def]
QED

Theorem split_prefix_append_len:
  LENGTH front = n ==> split_prefix n (front ++ back) = SOME (front,back)
Proof
  strip_tac >> gvs[split_prefix_append]
QED

Theorem read_rows_flat:
  !rows code. EVERY (\row. LENGTH row = 8) rows ==>
    read_rows (LENGTH rows) (FLAT rows ++ code) = SOME (rows,code)
Proof
  Induct >- simp[read_rows_def] >>
  rw[] >> simp[read_rows_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
               split_prefix_append_len]
QED

Theorem wire_admit_row:
  LENGTH question = 7 ==>
    vat_wire (7::(question ++ row)) = (if admit_row question row then [1] else [0])
Proof
  rw[vat_wire_def,do_admit_row_def,split_prefix_append_len]
QED

Theorem wire_eval_expr:
  EVERY (\row. LENGTH row = 8) rows ==>
    vat_wire (8::LENGTH rows::(FLAT rows ++ code)) =
      (case eval_expr rows code of NONE => [0] | SOME n => [1;n])
Proof
  simp[vat_wire_def,do_eval_expr_def,read_rows_flat]
QED

Theorem wire_image_compatible:
  (cmd < 7 \/ cmd = 30 \/ cmd = 31 \/ 38 < cmd) ==>
  vat_wire (cmd::args) = image_wire (cmd::args)
Proof
  rw[vat_wire_def] >> fs[]
QED

Theorem wire_clock_cut:
  vat_wire (9::level::LENGTH ranks::LENGTH edges::(pack_pairs ranks ++ pack_pairs edges)) =
  if valid_clock ranks edges then 1::clock_cut level ranks else [0]
Proof
  `take_pairs (LENGTH edges) (pack_pairs edges) = SOME (edges,[])`
    by metis_tac[take_pairs_pack,APPEND_NIL] >>
  simp[vat_wire_def,do_clock_def,take_pairs_pack]
QED

Theorem read_evidence_flat:
  EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) facts ==>
  read_evidence (LENGTH ds::LENGTH facts::(FLAT ds ++ FLAT facts)) = SOME (ds,facts)
Proof
  strip_tac >>
  `take_rows 8 (LENGTH facts) (FLAT facts) = SOME (facts,[])`
    by metis_tac[take_rows_flat,APPEND_NIL] >>
  simp[read_evidence_def,take_rows_flat]
QED

Theorem wire_fiber_mask:
  EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) facts ==>
  vat_wire (10::LENGTH ds::LENGTH facts::(FLAT ds ++ FLAT facts)) = 1::demand_mask ds facts
Proof
  simp[vat_wire_def,do_fiber_def,read_evidence_flat]
QED

Theorem wire_regraft:
  vat_wire [11;w;a;k;e;w';a';k';e';if active then 1 else 0;
            base;ver;if ready then 1 else 0] =
    [1;regraft_decision [w;a;k;e] [w';a';k';e'] base ver active ready]
Proof
  Cases_on `active` >> Cases_on `ready` >> simp[vat_wire_def,do_regraft_def]
QED

Theorem wire_admits_regraft_iff:
  (vat_wire [11;w;a;k;e;w';a';k';e';if active then 1 else 0;
             base;ver;if ready then 1 else 0] = [1;0]) <=>
  w = w' /\ a = a' /\ k = k' /\ e = e' /\ active /\ base = ver /\ ready
Proof
  simp[wire_regraft,admit_regraft_iff]
QED

Theorem wire_settlement:
  mode < 2 /\ EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) facts ==>
  vat_wire (12::mode::w::a::k::e::w'::a'::k'::e'::(if active then 1 else 0)::
            base::ver::LENGTH ds::LENGTH facts::(FLAT ds ++ FLAT facts)) =
    1::regraft_decision [w;a;k;e] [w';a';k';e'] base ver active
          (mask_ready mode (demand_mask ds facts))::demand_mask ds facts
Proof
  Cases_on `active` >> simp[vat_wire_def,do_settlement_def,read_evidence_flat]
QED

Theorem wire_view_members:
  EVERY (\row. LENGTH row = 7) catalog ==>
  vat_wire (13::(if leafOnly then 1 else 0)::level::grp::LENGTH ranks::
       LENGTH edges::LENGTH catalog::(pack_pairs ranks ++ (pack_pairs edges ++ FLAT catalog))) =
  case view_members leafOnly level grp ranks edges catalog of
    NONE => [0] | SOME selected => 1::FLAT selected
Proof
  strip_tac >>
  `take_rows 7 (LENGTH catalog) (FLAT catalog) = SOME (catalog,[])`
    by metis_tac[take_rows_flat,APPEND_NIL] >>
  Cases_on `leafOnly` >>
  simp[vat_wire_def,do_view_members_def,do_projection_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_pairs_pack]
QED

Definition class_packet_def:
  class_packet anchor leaf level group ranks edges catalog =
    15 :: anchor :: (if leaf then 1 else 0) :: level :: group :: LENGTH ranks ::
        LENGTH edges :: LENGTH catalog :: (pack_pairs ranks ++ (pack_pairs edges ++ FLAT catalog))
End

(* Reduce these opcodes on an open tail before substituting framed
   payloads, which the full dispatcher would duplicate in every branch. *)
Triviality framed_dispatch:
  vat_wire (14 :: ws) = do_common_witness ws /\
  vat_wire (15 :: ws) = do_clock_class ws /\
  vat_wire (16 :: ws) = do_transport ws
Proof simp[vat_wire_def]
QED
Theorem wire_clock_class:
  EVERY (\row. LENGTH row = 7) catalog ==>
  vat_wire (class_packet aid leafOnly level grp ranks edges catalog) =
    case clock_class aid leafOnly level grp ranks edges catalog of
      NONE => [0] | SOME selected => 1::FLAT selected
Proof
  strip_tac >>
  `take_rows 7 (LENGTH catalog) (FLAT catalog) = SOME (catalog,[])`
    by (mp_tac (Q.SPECL [`catalog`,`[]`] (Q.INST [`width` |-> `7`] take_rows_flat)) >> simp[]) >>
  Cases_on `leafOnly` >>
  simp[framed_dispatch,class_packet_def,do_clock_class_def,do_projection_def,
       GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_pairs_pack]
QED

Definition common_packet_def:
  common_packet w certified current rows =
    14 :: w :: LENGTH certified :: LENGTH current ::
        (certified ++ (current ++ (LENGTH rows :: pack_cases rows)))
End

Theorem wire_common_witness:
  vat_wire (common_packet w certified current rows) =
    [1;common_decision current certified rows w]
Proof
  `take_cases (LENGTH rows) (pack_cases rows) = SOME (rows,[])`
    by metis_tac[take_cases_pack,APPEND_NIL] >>
  simp[framed_dispatch,common_packet_def,do_common_witness_def,take_fields_append,
       GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Theorem native_common_witness_iff:
  (vat_wire (common_packet w certified current rows) = [1;0] <=>
   current = certified /\ rows <> [] /\ !id allowed. MEM (id,allowed) rows ==> MEM w allowed)
Proof
  simp[wire_common_witness,common_decision_exact]
QED

Definition transport_packet_def:
  transport_packet w archive target =
    16 :: w :: LENGTH archive :: LENGTH target :: (pack_cases archive ++ pack_cases target)
End

Theorem wire_transport:
  vat_wire (transport_packet w archive target) =
    if common_value archive w then 1 :: transport_mask archive target else [0]
Proof
  `take_cases (LENGTH target) (pack_cases target) = SOME (target,[])`
    by metis_tac[take_cases_pack,APPEND_NIL] >>
  simp[framed_dispatch,transport_packet_def,do_transport_def,take_cases_pack]
QED

Theorem read_events_encode[simp]:
  read_codes read_event (MAP event_code es) = SOME es
Proof
  Induct_on `es` >> simp[read_codes_def] >>
  Cases_on `h` >> simp[event_code_def,read_event_def]
QED

Theorem read_addrs_encode[simp]:
  read_codes read_addr (MAP addr_code ps) = SOME ps
Proof
  Induct_on `ps` >> simp[read_codes_def] >>
  Cases_on `h` >> simp[addr_code_def,read_addr_def] >>
  Cases_on `s` >> simp[addr_code_def,read_addr_def]
QED

Theorem cut_events[simp]:
  !es suffix. cut_field (MAP event_code es ++ 9::suffix) = SOME (MAP event_code es,suffix)
Proof
  Induct >> simp[cut_field_def] >> Cases_on `h` >> simp[event_code_def]
QED

Theorem read_delivery_encode[simp]:
  read_delivery (MAP event_code expected ++ 9::encode_receipt (Receipt actual tr)) =
    SOME (expected,Receipt actual tr)
Proof
  simp_tac (bool_ss ++ pairSimps.gen_beta_ss)
    [read_delivery_def,encode_receipt_def,cut_events,read_events_encode,
     read_addrs_encode,optionTheory.option_case_def,pairTheory.pair_case_thm]
QED

Theorem encoded_settle:
  do_settle image sealed (MAP event_code expected ++ 9::encode_receipt (Receipt actual tr)) =
    encode_result (try_settle expected image (Receipt actual tr) sealed)
Proof
  simp_tac (bool_ss ++ pairSimps.gen_beta_ss)
    [do_settle_def,read_delivery_encode,optionTheory.option_case_def,pairTheory.pair_case_thm]
QED

Theorem program_admission:
  settle_program image sealed code expected (Receipt actual trail) = SOME reply ==>
    program_valid code /\ ~sealed /\ actual = expected /\
    checks expected (anchor image) trail /\
    run_program code (anchor image) trail = SOME reply
Proof
  rw[settle_program_def] >> gvs[try_settle_def, restore_def, AllCaseEqs()] >>
  metis_tac[]
QED
