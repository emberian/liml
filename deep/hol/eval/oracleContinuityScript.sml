(*
  E1: CakeML's functional big-step semantics depends continuously on a list
  FFI oracle.

  The oracle answers FFI calls from a list: INR bytes is a reply, INL out
  ends the program with that outcome, and an empty list ends it with
  FFI_diverged ("starved").  Theorem evaluate_lext says how a run changes
  when replies are appended to the list:
    - a run that did not starve is unchanged, the appended replies are left
      unconsumed;
    - a run that starved at a call (n,conf,ws) is the common prefix of every
      extension: if the first appended entry refuses the call, the extended
      run ends at the same state with that outcome; if it answers the call,
      the extended run's events continue with exactly that call and answer.
  There is no hypothesis on eval_state: the induction goes through Eval.

  lorc is definitionally the list_oracle of backend_itreeProofTheory (see
  oracleItreeTheory.lorc_eq); it is restated here so that this theory needs
  only the source semantics.
*)
Theory oracleContinuity
Ancestors
  ffi semanticPrimitives semanticPrimitivesProps evaluate evaluateProps
Libs
  preamble

Definition lorc_def:
  lorc (name:ffiname) [] (bytes1:word8 list) (bytes2:word8 list) =
    Oracle_final FFI_diverged ∧
  lorc name (INR x::rest) bytes1 bytes2 = Oracle_return rest x ∧
  lorc name (INL l::rest) bytes1 bytes2 = Oracle_final l
End

(* the outcome with which the head of ext refuses a call with array ws;
   NONE when it answers the call *)
Definition refusal_def:
  refusal (ext:(ffi_outcome + word8 list) list) (ws:word8 list) =
    case ext of
    | [] => SOME FFI_diverged
    | INL out :: _ => SOME out
    | INR y :: _ => if LENGTH y = LENGTH ws then NONE else SOME FFI_failed
End

Overload lext[local] =
  “λext (f:(ffi_outcome + word8 list) list ffi_state).
     f with ffi_state := f.ffi_state ++ ext”

Overload starve[local] =
  “λn conf ws. Rerr (Rabort (Rffi_error (Final_event n conf ws FFI_diverged)))”

Theorem lorc_apply[local] =
  SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE lorc_def]
    ``lorc name l ws1 ws2``;

(* ---------- one FFI call ---------- *)

Theorem call_FFI_lext:
  f.oracle = lorc ⇒
  (∀f' ws'. call_FFI f n conf ws = FFI_return f' ws' ⇒
     f'.oracle = lorc ∧
     call_FFI (lext ext f) n conf ws = FFI_return (lext ext f') ws') ∧
  (∀e. call_FFI f n conf ws = FFI_final e ⇒
     (f.ffi_state ≠ [] ⇒ call_FFI (lext ext f) n conf ws = FFI_final e) ∧
     (f.ffi_state = [] ⇒
        e = Final_event n conf ws FFI_diverged ∧
        (∀out. refusal ext ws = SOME out ⇒
           call_FFI (lext ext f) n conf ws =
             FFI_final (Final_event n conf ws out)) ∧
        (refusal ext ws = NONE ⇒
           ∃f2 ws2. call_FFI (lext ext f) n conf ws = FFI_return f2 ws2 ∧
                    LENGTH ws2 = LENGTH ws ∧
                    f2.io_events =
                      f.io_events ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))])))
Proof
  strip_tac >> simp[call_FFI_def] >>
  Cases_on `n = ExtCall «»` >> simp[] >>
  Cases_on `f.ffi_state` >> simp[lorc_apply, refusal_def]
  >- (
    Cases_on `ext` >> simp[lorc_apply] >>
    Cases_on `h` >> simp[lorc_apply] >> rw[] >>
    gvs[ffi_state_component_equality]) >>
  Cases_on `h` >> simp[lorc_apply] >> rw[] >>
  gvs[ffi_state_component_equality]
QED

(* ---------- one primitive operation ---------- *)

Theorem do_app_not_FFI[local]:
  do_app (refs, f:'ffi ffi_state) op vs = SOME ((refs', f'), r) ∧
  (∀n. op ≠ FFI n) ⇒
  f' = f ∧ (∀e. r ≠ Rerr (Rabort (Rffi_error e))) ∧
  ∀f2:'ffi ffi_state. do_app (refs, f2) op vs = SOME ((refs', f2), r)
Proof
  disch_then (strip_assume_tac o REWRITE_RULE [do_app_cases]) >>
  rw[do_app_def] >> gvs[thunk_op_def, AllCaseEqs()] >>
  TRY (pairarg_tac >> gvs[])
QED

Theorem do_app_lext:
  do_app (refs, f) op vs = SOME ((refs', f'), r) ∧ f.oracle = lorc ⇒
  f'.oracle = lorc ∧
  ∀ext.
    ((∀n conf ws. r = starve n conf ws ⇒ f'.ffi_state ≠ []) ⇒
       do_app (refs, lext ext f) op vs = SOME ((refs', lext ext f'), r)) ∧
    (∀n conf ws. r = starve n conf ws ∧ f'.ffi_state = [] ⇒
       (∀out. refusal ext ws = SOME out ⇒
          do_app (refs, lext ext f) op vs =
            SOME ((refs', lext ext f'),
                  Rerr (Rabort (Rffi_error (Final_event n conf ws out))))) ∧
       (refusal ext ws = NONE ⇒
          ∃refs2 f2 r2.
            do_app (refs, lext ext f) op vs = SOME ((refs2, f2), r2) ∧
            f2.io_events =
              f'.io_events ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))]))
Proof
  strip_tac >>
  `f'.oracle = lorc` by (
    imp_res_tac do_app_call_FFI_rel >>
    imp_res_tac RTC_call_FFI_rel_consts >> gvs[]) >>
  simp[] >>
  reverse (Cases_on `∃m. op = FFI m`)
  >- (gvs[] >> drule_all do_app_not_FFI >> strip_tac >> gvs[]) >>
  gvs[] >>
  qpat_x_assum `do_app _ _ _ = _` mp_tac >>
  simp[do_app_def] >>
  rpt (TOP_CASE_TAC >> gvs[]) >>
  rpt strip_tac >> gvs[] >>
  assume_tac (Q.INST [`n`|->`ExtCall m`,
                      `conf`|->`MAP (n2w ∘ ORD) (explode m')`,
                      `ws`|->`l`] call_FFI_lext) >>
  Cases_on `f.ffi_state = []` >> gvs[] >>
  gvs[store_assign_def, store_lookup_def, store_v_same_type_def]
QED

(* ---------- the semantics ---------- *)

Overload sext[local] =
  “λext (s:(ffi_outcome + word8 list) list state).
     s with ffi := (s.ffi with ffi_state := s.ffi.ffi_state ++ ext)”

(* what the run from the extended list (X) must be, given the run (s',r)
   from the original list *)
Definition ext_ok_def:
  ext_ok ext (s':(ffi_outcome + word8 list) list state, r:('a,v) result) X ⇔
    s'.ffi.oracle = lorc ∧
    ((∀n conf ws. r = starve n conf ws ⇒ s'.ffi.ffi_state ≠ []) ⇒
       X = (sext ext s', r)) ∧
    (∀n conf ws. r = starve n conf ws ∧ s'.ffi.ffi_state = [] ⇒
       (∀out. refusal ext ws = SOME out ⇒
          X = (sext ext s',
               Rerr (Rabort (Rffi_error (Final_event n conf ws out))))) ∧
       (refusal ext ws = NONE ⇒
          s'.ffi.io_events ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))] ≼
          (FST X).ffi.io_events))
End

Theorem ext_ok_simple:
  (∀e. r ≠ Rerr (Rabort (Rffi_error e))) ⇒
  (ext_ok ext (s', r) X ⇔ s'.ffi.oracle = lorc ∧ X = (sext ext s', r))
Proof
  rw[ext_ok_def]
QED

Theorem ext_ok_simps[local,simp] = LIST_CONJ [
  ext_ok_simple |> Q.INST [`r`|->`Rval v`] |> SIMP_RULE (srw_ss()) [],
  ext_ok_simple |> Q.INST [`r`|->`Rerr (Rraise v)`] |> SIMP_RULE (srw_ss()) [],
  ext_ok_simple |> Q.INST [`r`|->`Rerr (Rabort Rtype_error)`]
                |> SIMP_RULE (srw_ss()) [],
  ext_ok_simple |> Q.INST [`r`|->`Rerr (Rabort Rtimeout_error)`]
                |> SIMP_RULE (srw_ss()) []];

(* an error of a sub-evaluation that the enclosing construct passes on *)
Theorem ext_ok_prop:
  ext_ok ext (s', Rerr e) X1 ∧
  (∀st e'. X1 = (st, Rerr e') ∧ ((∃a. e = Rabort a) ⇒ ∃a'. e' = Rabort a') ⇒
           X = (st, Rerr e')) ∧
  io_events_mono (FST X1).ffi (FST X).ffi ⇒
  ext_ok ext (s', Rerr e) X
Proof
  rw[ext_ok_def] >> gvs[] >>
  gvs[io_events_mono_def] >> metis_tac[IS_PREFIX_TRANS]
QED

Theorem app_simple_ok[local]:
  do_app (st.refs, st.ffi) op vs = SOME ((refs, ffi), r) ∧
  st.ffi.oracle = lorc ⇒
  ext_ok ext (st with <|refs := refs; ffi := ffi|>, list_result r)
    (case do_app (st.refs, lext ext st.ffi) op vs of
       NONE => (sext ext st, Rerr (Rabort Rtype_error))
     | SOME ((refs',ffi'),r) =>
         (st with <|refs := refs'; ffi := ffi'|>, list_result r))
Proof
  strip_tac >> drule_all do_app_lext >> strip_tac >>
  pop_assum (qspec_then `ext` strip_assume_tac) >>
  Cases_on `r` >> gvs[ext_ok_def] >>
  rw[] >> gvs[] >> res_tac >> gvs[]
QED

val chain_tac =
  rpt (qpat_x_assum `io_events_mono _ _` mp_tac) >>
  rpt (pop_assum kall_tac) >>
  metis_tac[io_events_mono_trans, io_events_mono_refl];

(* pass on the error of the sub-evaluation whose induction hypothesis is
   an ext_ok fact about an Rerr *)
val prop_tac =
  qpat_x_assum `∀ext. ext_ok ext (_, Rerr _) _` (qspec_then `ext` assume_tac) >>
  drule_then irule ext_ok_prop >>
  conj_tac
  >- (rw[] >> gvs[]) >>
  simp[] >> rpt (TOP_CASE_TAC >> gvs[]) >>
  TRY (qmatch_goalsub_abbrev_tac `FST XX` >> Cases_on `XX` >>
       gvs[markerTheory.Abbrev_def] >> pop_assum (assume_tac o SYM)) >>
  gvs[AllCaseEqs()] >>
  imp_res_tac evaluate_io_events_mono_imp >>
  imp_res_tac do_app_io_events_mono >> gvs[] >>
  chain_tac;

Theorem evaluate_lext:
  (∀(s:(ffi_outcome + word8 list) list state) env es s' r.
     evaluate s env es = (s', r) ∧ s.ffi.oracle = lorc ⇒
     ∀ext. ext_ok ext (s', r) (evaluate (sext ext s) env es)) ∧
  (∀(s:(ffi_outcome + word8 list) list state) env v pes errv s' r.
     evaluate_match s env v pes errv = (s', r) ∧ s.ffi.oracle = lorc ⇒
     ∀ext. ext_ok ext (s', r) (evaluate_match (sext ext s) env v pes errv)) ∧
  (∀(s:(ffi_outcome + word8 list) list state) env ds s' r.
     evaluate_decs s env ds = (s', r) ∧ s.ffi.oracle = lorc ⇒
     ∀ext. ext_ok ext (s', r) (evaluate_decs (sext ext s) env ds))
Proof
  ho_match_mp_tac full_evaluate_ind >> rpt conj_tac >>
  rpt strip_tac >>
  qpat_x_assum `_ = (s', r)` mp_tac >>
  ONCE_REWRITE_TAC[full_evaluate_def] >> strip_tac >>
  gvs[AllCaseEqs(), dec_clock_def, do_eval_res_def, combine_dec_result_def] >>
  TRY (first_x_assum (qspec_then `ext` ACCEPT_TAC)) >>
  TRY (drule_then (simp o single) do_app_NONE_ffi >> NO_TAC) >>
  TRY (irule app_simple_ok >> simp[] >> NO_TAC) >>
  prop_tac
QED

(* The same theorem for whole programs with ext_ok unfolded, as used
   downstream. *)
Theorem evaluate_decs_lext:
  evaluate_decs (s:(ffi_outcome + word8 list) list state) env ds = (s', r) ∧
  s.ffi.oracle = lorc ⇒
  s'.ffi.oracle = lorc ∧
  ∀ext.
    ((∀n conf ws. r = starve n conf ws ⇒ s'.ffi.ffi_state ≠ []) ⇒
       evaluate_decs (sext ext s) env ds = (sext ext s', r)) ∧
    (∀n conf ws. r = starve n conf ws ∧ s'.ffi.ffi_state = [] ⇒
       (∀out. refusal ext ws = SOME out ⇒
          evaluate_decs (sext ext s) env ds =
            (sext ext s',
             Rerr (Rabort (Rffi_error (Final_event n conf ws out))))) ∧
       (refusal ext ws = NONE ⇒
          s'.ffi.io_events ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))] ≼
          (FST (evaluate_decs (sext ext s) env ds)).ffi.io_events))
Proof
  strip_tac >> drule_all (cj 3 evaluate_lext) >>
  simp[ext_ok_def] >> metis_tac[]
QED
