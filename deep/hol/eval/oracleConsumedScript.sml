(*
  Consequences of oracleContinuityTheory.evaluate_lext: what a list-oracle
  run consumes, and truncation of unconsumed replies.
*)
Theory oracleConsumed
Ancestors
  ffi semanticPrimitives evaluate evaluateProps oracleContinuity
Libs
  preamble

Overload sext[local] =
  “λext (s:(ffi_outcome + word8 list) list state).
     s with ffi := (s.ffi with ffi_state := s.ffi.ffi_state ++ ext)”

Overload starve[local] =
  “λn conf ws. Rerr (Rabort (Rffi_error (Final_event n conf ws FFI_diverged)))”

Theorem lorc_apply[local] =
  SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE lorc_def]
    ``lorc name l ws1 ws2``;

(* ---------- what a list oracle run consumes ---------- *)

(* replies are consumed from the front, one per recorded event, and nothing
   else changes *)
Theorem lorc_consumed:
  ∀f f'. RTC call_FFI_rel f f' ⇒ f.oracle = lorc ⇒
    f'.oracle = lorc ∧
    ∃used evs.
      f.ffi_state = MAP INR used ++ f'.ffi_state ∧
      f'.io_events = f.io_events ++ evs ∧ LENGTH evs = LENGTH used
Proof
  ho_match_mp_tac RTC_INDUCT >> conj_tac >- rw[] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  gvs[call_FFI_rel_def, call_FFI_def, AllCaseEqs()] >>
  TRY (qexists_tac `used` >> simp[] >> NO_TAC) >>
  Cases_on `f.ffi_state` >> gvs[lorc_apply] >>
  Cases_on `h` >> gvs[lorc_apply] >>
  qexists_tac `t::used` >> simp[]
QED

Theorem evaluate_decs_lorc_consumed:
  evaluate_decs (s:(ffi_outcome + word8 list) list state) env ds = (s', r) ∧
  s.ffi.oracle = lorc ⇒
  ∃used evs.
    s.ffi.ffi_state = MAP INR used ++ s'.ffi.ffi_state ∧
    s'.ffi.io_events = s.ffi.io_events ++ evs ∧ LENGTH evs = LENGTH used
Proof
  strip_tac >>
  qspecl_then [`s`,`env`,`ds`] mp_tac (cj 3 evaluate_call_FFI_rel) >>
  simp[] >> strip_tac >> drule lorc_consumed >> simp[]
QED

(* E1(b), truncation.  The statement in the plan ("a run that leaves l2
   unconsumed is the run from l1") is false when the run ends in an FFI
   error: an INL entry or a reply of the wrong length ends the run without
   being consumed.  The statement below excludes those results.  It is a
   goal, not a theorem: it follows from evaluate_decs_lext and
   evaluate_decs_lorc_consumed by counting events, and the proof is not
   finished. *)
Definition evaluate_decs_truncate_goal_def:
  evaluate_decs_truncate_goal ⇔
    ∀(s:(ffi_outcome + word8 list) list state) env ds l2 s2 r t.
      evaluate_decs (sext l2 s) env ds = (s2, r) ∧
      s.ffi.oracle = lorc ∧ s2.ffi.ffi_state = t ++ l2 ∧
      (∀e. r ≠ Rerr (Rabort (Rffi_error e))) ⇒
      evaluate_decs s env ds = (s2 with ffi := s2.ffi with ffi_state := t, r)
End
