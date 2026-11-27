Theory vatProgram
Ancestors
  liveVat arithmetic list option

(* A program is a postfix word over five natural-number instructions.
   Its only value type is addr. Depth checking needs no image or receipt. *)
Definition depth_step_def:
  depth_step (instr:num) (depth:num) =
    if instr < 3 then SOME (SUC depth)
    else if instr = 3 /\ 1 <= depth then SOME depth
    else if instr = 4 /\ 3 <= depth then SOME (depth - 2)
    else NONE
End

Definition stack_check_def:
  stack_check [] depth = (depth = 1) /\
  stack_check (instr::rest) depth =
    case depth_step instr depth of
      NONE => F
    | SOME d => stack_check rest d
End

Definition program_valid_def:
  program_valid code = stack_check code 0
End

(* Stack head is top. IF_ARRIVAL consumes [otherwise, when_arrived, test]
   and leaves a single value. No instruction can inspect a raw run tag. *)
Definition stack_step_def:
  stack_step (instr:num) home tr stk =
    if instr = 0 then SOME (home::stk)
    else if instr = 1 then SOME (first_slot home tr::stk)
    else if instr = 2 then SOME (tip home tr::stk)
    else if instr = 3 then
      (case stk of [] => NONE | x::xs => SOME (opposite x::xs))
    else if instr = 4 then
      (case stk of z::y::x::xs => SOME ((if x = Arrival then y else z)::xs)
                 | _ => NONE)
    else NONE
End

Definition run_stack_def:
  run_stack [] home tr stk = (case stk of [v] => SOME v | _ => NONE) /\
  run_stack (instr::rest) home tr stk =
    case stack_step instr home tr stk of
      NONE => NONE
    | SOME new => run_stack rest home tr new
End

Definition run_program_def:
  run_program code home tr = run_stack code home tr []
End

(* The abstract depth machine precisely tracks each concrete reduction. *)
Theorem depth_step_exact:
  OPTION_MAP LENGTH (stack_step i home tr stk) = depth_step i (LENGTH stk)
Proof
  Cases_on `stk`
  >- (rw[stack_step_def, depth_step_def] >> fs[] >> decide_tac)
  >> Cases_on `t`
  >- (rw[stack_step_def, depth_step_def] >> fs[] >> decide_tac)
  >> Cases_on `t'`
  >- (rw[stack_step_def, depth_step_def] >> fs[] >> decide_tac)
  >> rw[stack_step_def, depth_step_def] >> fs[] >> decide_tac
QED

Theorem run_stack_exact:
  !code home tr stk. IS_SOME (run_stack code home tr stk) <=>
                     stack_check code (LENGTH stk)
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `stk` >> simp[run_stack_def, stack_check_def] >>
      Cases_on `t` >> simp[])
  >> rpt gen_tac >>
     `OPTION_MAP LENGTH (stack_step h home tr stk) = depth_step h (LENGTH stk)`
       by simp[depth_step_exact] >>
     simp[run_stack_def, stack_check_def] >>
     pop_assum (SUBST1_TAC o SYM) >>
     Cases_on `stack_step h home tr stk` >> simp[]
QED

Theorem program_valid_iff_returns:
  !code home tr. program_valid code <=> IS_SOME (run_program code home tr)
Proof
  simp[program_valid_def, run_program_def, run_stack_exact]
QED

Theorem ill_typed_rejected:
  ~program_valid code ==> run_program code home tr = NONE
Proof
  mp_tac (Q.SPECL [`code`, `home`, `tr`] program_valid_iff_returns) >>
  Cases_on `run_program code home tr` >> simp[]
QED

Theorem legacy_programs:
  run_program [1] (Old p) tr = SOME (execute (Saved Echo p) tr) /\
  run_program [1;3] (Old p) tr = SOME (execute (Saved Other p) tr)
Proof
  simp[run_program_def, run_stack_def, stack_step_def, execute_def]
QED

Theorem arrival_program:
  run_program [2;1;0;4] home tr =
    SOME (if tip home tr = Arrival then first_slot home tr else home)
Proof
  simp[run_program_def, run_stack_def, stack_step_def]
QED

Theorem authored_growing_fork:
  program_valid [2;1;0;4] /\
  run_program [2;1;0;4] (Old Lhs) [Arrival;Old Lhs;Old Lhs] = SOME (Old Lhs) /\
  run_program [2;1;0;4] (Old Lhs) [Arrival;Old Lhs;Old Rhs] = SOME (Old Rhs) /\
  run_program [2;1;0;4] (Old Lhs) [Old Rhs;Old Rhs] = SOME (Old Lhs)
Proof
  EVAL_TAC
QED

(* Two accepted trails are indistinguishable to every program exactly when
   their three address registers agree. Thus a new program can change how a
   run is observed without receiving the event tags or examining the tape. *)
Theorem stack_observations_suffice:
  first_slot home ta = first_slot home tb /\ tip home ta = tip home tb ==>
  !code stk. run_stack code home ta stk = run_stack code home tb stk
Proof
  strip_tac >> Induct >> simp[run_stack_def] >> rpt gen_tac >>
  `stack_step h home ta stk = stack_step h home tb stk` by simp[stack_step_def] >>
  pop_assum SUBST1_TAC >> Cases_on `stack_step h home tb stk` >> simp[]
QED

Theorem program_observations_exact:
  (!code. program_valid code ==>
     run_program code ha ta = run_program code hb tb) <=>
  ha = hb /\ first_slot ha ta = first_slot hb tb /\ tip ha ta = tip hb tb
Proof
  eq_tac
  >- (strip_tac >>
      qpat_x_assum `!code. _` (fn th =>
        map_every mp_tac (map (fn code => Q.SPEC code th) [`[0]`,`[1]`,`[2]`])) >>
      simp[run_program_def, run_stack_def, stack_step_def, program_valid_def,
           stack_check_def, depth_step_def]) >>
  rw[run_program_def] >> irule stack_observations_suffice >> simp[]
QED
