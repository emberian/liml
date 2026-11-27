Theory dynamicTraceSplit
Ancestors
  residentDynamics list option pair

(* Decode one instruction tree from the front of a receipt tape. The handler
   supplies the same closed transition function as the run interpreter. A
   recorded call must match even the proof identifier or refusal reason. *)
Definition follow_decoded_def:
  follow_decoded k NONE = NONE /\
  follow_decoded k (SOME (tail,s,Returned v)) = k s v tail /\
  follow_decoded k (SOME (tail,s,Parked i)) = SOME (tail,s,Parked i) /\
  follow_decoded k (SOME (tail,s,Refused i)) = SOME (tail,s,Refused i) /\
  follow_decoded k (SOME (tail,s,BadScope)) = SOME (tail,s,BadScope)
End

Definition parse_trace_def:
  parse_trace H (DReturn t) env s tape =
     SOME (tape,s,case dget env t of NONE => BadScope | SOME v => Returned v) /\
  parse_trace H (DCall c t) env s tape =
     (case dget env t of
        NONE => SOME (tape,s,BadScope)
      | SOME v =>
        let (w,a) = H s c v in
          case tape of [] => NONE
             | m::tail => if m = Performed c v a then SOME (tail,w,outcome_of a)
                          else NONE) /\
  parse_trace H (DTest a b) env s tape =
     SOME (tape,s,case (dget env a,dget env b) of
        (SOME x,SOME y) => if x = y then Returned 0 else Refused 0 | _ => BadScope) /\
  parse_trace H (DAlt p q) env s tape =
     (case tape of Arm b::tail =>
         if b then parse_trace H q env s tail else parse_trace H p env s tail
       | _ => NONE) /\
  parse_trace H (DBind p q) env s tape =
     follow_decoded (λw v t. parse_trace H q (v::env) w t)
                    (parse_trace H p env s tape)
End

Theorem follow_inert[local]:
  (!v. r <> Returned v) ==> follow_decoded k (SOME (t,s,r)) = SOME (t,s,r)
Proof
  Cases_on `r` >> simp[follow_decoded_def]
QED

Theorem parse_actual_run:
  !p env s t w r. drun H p env s t w r ==>
    !rest. parse_trace H p env s (t ++ rest) = SOME (rest,w,r)
Proof
  Induct
  >- simp[drun_def,dexec_def,parse_trace_def]
  >- (rpt gen_tac >> Cases_on `dget env d0` >> simp[drun_def,dexec_def,parse_trace_def] >>
      Cases_on `H s d x` >> simp[] >> strip_tac >> gvs[])
  >- simp[drun_def,dexec_def,parse_trace_def]
  >- (simp[run_alt] >> rpt strip_tac >> gvs[parse_trace_def])
  >> simp[run_bind] >> rpt strip_tac
  >- (`t ++ rest = t' ++ (tl ++ rest)` by simp[APPEND_ASSOC] >>
      `parse_trace H p env s (t ++ rest) = SOME (tl ++ rest,w',Returned v)`
        by metis_tac[] >>
      `parse_trace H p' (v::env) w' (tl ++ rest) = SOME (rest,w,r)`
        by metis_tac[] >>
      pop_assum mp_tac >> pop_assum mp_tac >>
      rpt (pop_assum kall_tac) >> simp[parse_trace_def,follow_decoded_def])
  >> `parse_trace H p env s (t ++ rest) = SOME (rest,w,r)` by metis_tac[] >>
  PURE_REWRITE_TAC[parse_trace_def] >>
  qpat_x_assum `parse_trace H p env s (t ++ rest) = _` SUBST1_TAC >>
  irule follow_inert >> simp[]
QED

Theorem trace_prefix_unique:
  drun H p env s t w r /\ drun H p env s u z y /\ t ++ xs = u ++ ys ==>
  t = u /\ w = z /\ r = y /\ xs = ys
Proof
  strip_tac >>
  `SOME (xs,w,r) = SOME (ys,z,y)` by metis_tac[parse_actual_run] >> gvs[]
QED

Definition bind_cut_def:
  bind_cut H p q env s marks final r (frontTape,mid,v,tail) <=>
    drun H p env s frontTape mid (Returned v) /\
    drun H q (v::env) mid tail final r /\ marks = frontTape ++ tail
End

Theorem successful_bind_has_unique_cut:
  drun H (DBind p q) env s tr w (Returned n) <=>
    ?!cut. bind_cut H p q env s tr w (Returned n) cut
Proof
  simp[run_bind,EXISTS_UNIQUE_THM,EXISTS_PROD,FORALL_PROD,bind_cut_def] >>
  metis_tac[trace_prefix_unique,TypeBase.one_one_of ``:dresult``]
QED

(* Lexical scope and the whole initial world matter to this parsing law.
   With them fixed, the successful flat receipt reconstructs the second
   computation's actual environment as v::env and its world as mid. *)
Theorem parse_first_of_bind:
  bind_cut H p q env s marks final r (frontTape,mid,v,tail) ==>
    parse_trace H p env s marks = SOME (tail,mid,Returned v)
Proof
  simp[bind_cut_def] >> metis_tac[parse_actual_run]
QED

(* A successful replay on arbitrary input certifies an actual run prefix. *)
Theorem follow_character[local]:
  follow_decoded k z = SOME (tail,w,r) <=>
  (?xs mid v. z = SOME (xs,mid,Returned v) /\ k mid v xs = SOME (tail,w,r)) \/
  ((!v. r <> Returned v) /\ z = SOME (tail,w,r))
Proof
  Cases_on `z` >> simp[follow_decoded_def] >>
  PairCases_on `x` >> Cases_on `x2` >> Cases_on `r` >> simp[follow_decoded_def]
QED

Theorem parse_trace_sound:
  !p env s tape tail w r. parse_trace H p env s tape = SOME (tail,w,r) ==>
    ?prefix. drun H p env s prefix w r /\ tape = prefix ++ tail
Proof
  Induct
  >- (simp[parse_trace_def,drun_def,dexec_def] >> metis_tac[])
  >- (rpt gen_tac >> Cases_on `dget env d0`
      >- simp[parse_trace_def,drun_def,dexec_def] >>
      Cases_on `H s d x` >> Cases_on `tape` >> simp[parse_trace_def,drun_def,dexec_def] >>
      IF_CASES_TAC >> simp[] >> metis_tac[])
  >- (simp[parse_trace_def,drun_def,dexec_def] >> metis_tac[])
  >- (rpt gen_tac >> Cases_on `tape` >> simp[parse_trace_def] >> Cases_on `h` >>
      simp[] >> Cases_on `b` >> simp[run_alt] >> metis_tac[listTheory.APPEND])
  >> simp[parse_trace_def,follow_character,run_bind] >> metis_tac[APPEND_ASSOC]
QED

Theorem decoder_exact:
  parse_trace H p env s tape = SOME (tail,w,r) <=>
    ?prefix. drun H p env s prefix w r /\ tape = prefix ++ tail
Proof
  metis_tac[parse_trace_sound,parse_actual_run]
QED

Theorem decode_checks_proof_id:
  let h = (λ(s:num) c a. (s+1,Granted a 17));
      p = DBind (DCall DAsk (DLit 23)) (DReturn (DVar 0)) in
    parse_trace h p [] 2 [Performed DAsk 23 (Granted 23 17); Arm T] =
      SOME ([Arm T],3,Returned 23) /\
    parse_trace h p [] 2 [Performed DAsk 23 (Granted 23 99); Arm T] = NONE
Proof
  EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicTraceSplit");
