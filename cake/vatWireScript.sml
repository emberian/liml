Theory vatWire
Ancestors
  liveVat vatTurns vatProgram list option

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

Definition vat_wire_def:
  vat_wire (tokens:num list) =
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
