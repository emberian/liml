(*
  E3 (definition and goals): the interaction tree of a CakeML program read
  off the functional big-step semantics by probing it with list oracles.
  Unlike itree_semanticsEquivTheory.itree_of it is defined for programs that
  use Eval (no case of the small-step itree semantics is involved).

  The node reached by the replies rs is decided by the behaviour of the
  program against the oracle that holds exactly rs:
    terminates             -> Ret Termination
    fails                  -> Ret Error
    diverges               -> Div
    stops at an FFI call   -> Vis call (continue with rs ++ [reply])
  That this tree has the three-clause characterisation upstream proves for
  itree_of (alt_semanticsTheory.itree_semantics) is the goal
  itree_of_sem_spec_goal below; it is NOT proved here.
*)
Theory oracleItree
Ancestors
  ffi semanticPrimitives evaluate semantics semanticsProps lprefix_lub
  itree itree_semantics itree_semanticsProps itree_semanticsEquiv
  oracleContinuity oracleSemantics
Libs
  preamble

Definition probe_def:
  probe st env prog (rs:word8 list list) =
    @b. semantics_prog (st with ffi := lffi (MAP INR rs)) env prog b
End

Theorem probe_thm:
  semantics_prog (st with ffi := lffi (MAP INR rs)) env prog b ⇔
  probe st env prog rs = b
Proof
  rw[probe_def] >> eq_tac >> rw[]
  >- (SELECT_ELIM_TAC >> metis_tac[semantics_prog_deterministic]) >>
  SELECT_ELIM_TAC >> metis_tac[semantics_prog_total]
QED

Definition sem_step_def:
  sem_step st env prog rs =
    case probe st env prog rs of
    | Terminate Success _ => Ret' Termination
    | Terminate Resource_limit_hit _ => Ret' Error
    | Terminate (FFI_outcome (Final_event n conf ws out)) _ =>
        Vis' (n,conf,ws) (λy:word8 list. rs ++ [y])
    | Diverge _ => Div'
    | Fail => Ret' Error
End

Definition itree_of_sem_def:
  itree_of_sem st env prog = cml_itree_unfold_err (sem_step st env prog) []
End

(* E3 goal: the upstream characterisation, for every list oracle xs and
   with no hypothesis on st.eval_state *)
Definition itree_of_sem_spec_goal_def:
  itree_of_sem_spec_goal (st:'ffi semanticPrimitives$state) env prog ⇔
    ∀xs.
      (∀outcome io_list.
         semantics_prog (st with ffi := lffi xs) env prog
           (Terminate outcome io_list) ⇔
         ∃n io res.
           trace_prefix n (lorc, xs) (itree_of_sem st env prog) =
             (io, SOME res) ∧
           io_list = io ∧
           if outcome = Success then res = Termination
           else ∃s conf ws f.
                  outcome = FFI_outcome (Final_event s conf ws f) ∧
                  res = FinalFFI (s,conf,ws) f) ∧
      (∀io_trace.
         semantics_prog (st with ffi := lffi xs) env prog (Diverge io_trace) ⇔
         (∀n. ∃io. trace_prefix n (lorc, xs) (itree_of_sem st env prog) =
                     (io, NONE)) ∧
         lprefix_lub
           { fromList io | io |
             ∃n res. trace_prefix n (lorc, xs) (itree_of_sem st env prog) =
                       (io, res) }
           io_trace) ∧
      (semantics_prog (st with ffi := lffi xs) env prog Fail ⇔
       ∃n io. trace_prefix n (lorc, xs) (itree_of_sem st env prog) =
                (io, SOME Error))
End

(* E4 goal: where upstream has a tree, this is that tree *)
Definition itree_of_sem_agrees_goal_def:
  itree_of_sem_agrees_goal (st:'ffi semanticPrimitives$state) env prog ⇔
    (st.eval_state = NONE ⇒ itree_of_sem st env prog = itree_of st env prog)
End
