(*
  E2: the observable semantics of a CakeML program (semantics_prog), run
  against a list FFI oracle, is unchanged by appending replies it does not
  reach.  No hypothesis on eval_state.
*)
Theory oracleSemantics
Ancestors
  ffi semanticPrimitives evaluate evaluateProps semantics semanticsProps
  lprefix_lub oracleContinuity
Libs
  preamble

Overload starve[local] =
  “λn conf ws. Rerr (Rabort (Rffi_error (Final_event n conf ws FFI_diverged)))”

(* the list oracle as an initial FFI state (make_ffi of
   backend_itreeProofTheory) *)
Definition lffi_def:
  lffi (l:(ffi_outcome + word8 list) list) =
    <| oracle := lorc; ffi_state := l; io_events := [] |>
End

Theorem epwc_lext:
  evaluate_prog_with_clock (st with ffi := lffi l) env k prog = (f, r) ∧
  (∀n conf ws. r ≠ starve n conf ws) ⇒
  evaluate_prog_with_clock (st with ffi := lffi (l ++ ext)) env k prog =
    (f with ffi_state := f.ffi_state ++ ext, r)
Proof
  strip_tac >>
  Cases_on `evaluate_decs ((st with ffi := lffi l) with clock := k) env prog` >>
  gvs[evaluate_prog_with_clock_def] >>
  drule evaluate_decs_lext >> simp[lffi_def] >> strip_tac >>
  pop_assum (qspec_then `ext` mp_tac) >> gvs[lffi_def]
QED

(* a behaviour other than "the oracle ran out at an FFI call" *)
Definition settled_def:
  settled b ⇔
    ∀n conf ws io.
      b ≠ Terminate (FFI_outcome (Final_event n conf ws FFI_diverged)) io
End

Theorem semantics_prog_lext:
  semantics_prog (st with ffi := lffi l) env prog b ∧ settled b ⇒
  semantics_prog (st with ffi := lffi (l ++ ext)) env prog b
Proof
  Cases_on `b` >> rw[semantics_prog_def, settled_def] >>
  TRY (
    `∀k. evaluate_prog_with_clock (st with ffi := lffi (l ++ ext)) env k prog =
       ((FST (evaluate_prog_with_clock (st with ffi := lffi l) env k prog)) with
          ffi_state :=
            (FST (evaluate_prog_with_clock (st with ffi := lffi l) env k prog)).
              ffi_state ++ ext,
        Rerr (Rabort Rtimeout_error))` by (
     gen_tac >> first_x_assum (qspec_then `k` strip_assume_tac) >>
     drule epwc_lext >> simp[]) >>
    gvs[] >> NO_TAC) >>
  TRY (drule epwc_lext >> disch_then (qspec_then `ext` mp_tac) >>
       impl_tac >- (rpt strip_tac >> gvs[]) >> strip_tac >>
       goal_assum drule >> gvs[] >> NO_TAC) >>
  qexists_tac `k` >>
  Cases_on `evaluate_prog_with_clock (st with ffi := lffi l) env k prog` >>
  gvs[] >> drule epwc_lext >> simp[]
QED

(* the program, given exactly the entries l, stops at the FFI call
   (n,conf,ws) because the oracle has run out, having recorded io *)
Definition starved_at_def:
  starved_at st env prog l (n,conf,ws) io ⇔
    ∃k f. evaluate_prog_with_clock (st with ffi := lffi l) env k prog =
            (f, starve n conf ws) ∧
          f.ffi_state = [] ∧ f.io_events = io
End

Theorem epwc_starved:
  evaluate_prog_with_clock (st with ffi := lffi l) env k prog =
    (f, starve n conf ws) ∧ f.ffi_state = [] ⇒
  (∀out. refusal ext ws = SOME out ⇒
     evaluate_prog_with_clock (st with ffi := lffi (l ++ ext)) env k prog =
       (f with ffi_state := ext,
        Rerr (Rabort (Rffi_error (Final_event n conf ws out))))) ∧
  (refusal ext ws = NONE ⇒
     f.io_events ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))] ≼
     (FST (evaluate_prog_with_clock (st with ffi := lffi (l ++ ext)) env k
             prog)).io_events)
Proof
  strip_tac >>
  Cases_on `evaluate_decs ((st with ffi := lffi l) with clock := k) env prog` >>
  gvs[evaluate_prog_with_clock_def] >>
  drule evaluate_decs_lext >> simp[lffi_def] >> strip_tac >>
  pop_assum (qspec_then `ext` mp_tac) >> gvs[lffi_def, UNCURRY] >>
  rpt strip_tac >> res_tac >> gvs[]
QED

(* E2, starved run, first appended entry refuses the call: the program ends
   with that outcome and the same events *)
Theorem semantics_prog_starved_refuse:
  starved_at st env prog l (n,conf,ws) io ∧ refusal ext ws = SOME out ⇒
  semantics_prog (st with ffi := lffi (l ++ ext)) env prog
    (Terminate (FFI_outcome (Final_event n conf ws out)) io)
Proof
  rw[starved_at_def, semantics_prog_def] >>
  qexists_tac `k` >>
  drule_all epwc_starved >>
  disch_then (qspec_then `ext` mp_tac) >> simp[]
QED

(* E2, starved run, first appended entry answers the call: every behaviour
   of the extended run continues with exactly that call and answer.  A goal,
   not a theorem: it follows from epwc_starved with clock monotonicity
   (evaluate_decs_ffi_mono_clock, evaluate_decs_add_to_clock) and the
   upper-bound half of lprefix_lub; the proof is not written. *)
Definition semantics_prog_starved_answer_goal_def:
  semantics_prog_starved_answer_goal (st:'ffi semanticPrimitives$state) ⇔
    ∀env prog l n conf ws io ext b.
      starved_at st env prog l (n,conf,ws) io ∧ refusal ext ws = NONE ∧
      semantics_prog (st with ffi := lffi (l ++ ext)) env prog b ⇒
      (∀out io'. b = Terminate out io' ⇒
         io ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))] ≼ io') ∧
      (∀t. b = Diverge t ⇒
         LPREFIX
           (fromList (io ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))])) t)
End
