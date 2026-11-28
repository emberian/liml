Theory scopedGrantPolicy
Ancestors scopedOperationExecution scopedOperationProgram residentSubscription
          residentSource residentExpr numpair option list rich_list pair arithmetic

(* The receiver supplies a numeric action and an encoding of the entire typed
   operation. All eleven lexical variables have type Nat. The receiving policy
   owns the last cell. Each bound operation is distinguished from an unbound
   one even when its epoch is zero. *)
Datatype:
  scp_grant = <| scp_action : num; scp_epoch : num; scp_bound : bool;
    scp_issuer_branch : num; scp_issuer_vat : num; scp_operation : num;
    scp_receiver_branch : num; scp_receiver_vat : num;
    scp_sender_branch : num; scp_sender_vat : num |>
End
Definition scp_inputs_def:
  scp_inputs g s = [g.scp_action; g.scp_epoch; if g.scp_bound then 1 else 0;
    g.scp_issuer_branch; g.scp_issuer_vat; g.scp_operation;
    g.scp_receiver_branch; g.scp_receiver_vat; g.scp_sender_branch;
    g.scp_sender_vat; (s:num)]
End

(* An empty row bank and empty answer history constrain the program to a
   decision at this grant. An outstanding call, fault or wrong result type
   yields no transition. A false decision may compute a perfectly good
   candidate state. Only an affirmative decision installs that state. *)
Definition scp_answer_def:
  scp_answer p g s b u <=>
    so_run (scp_inputs g s) [] [] p =
      SOValue (SOPair SOBool SONat) (npair (if b then 1 else 0) u)
End
Definition scp_step_def:
  scp_step p g s =
    case so_run_with soe_terms (scp_inputs g s) [] [] p of
      SOValue ty v =>
        if ty = SOPair SOBool SONat /\ nfst v = 1 then SOME (nsnd v) else NONE
    | _ => NONE
End
Theorem scp_step_exact:
  scp_step p g s = SOME u <=> scp_answer p g s T u
Proof
  simp[scp_step_def,soe_program_exact,scp_answer_def] >>
  Cases_on `so_run (scp_inputs g s) [] [] p` >> simp[] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[npair,nfst_npair,nsnd_npair]
QED

Theorem scp_refusal:
  scp_answer p g s F candidate ==> scp_step p g s = NONE
Proof
  Cases_on `scp_step p g s` >> gvs[scp_step_exact,scp_answer_def]
QED

(* For a returned pair each relational operand below means an actual
   AppReturns on vat_wire_v with opcode 8. This covers decisions which
   compute a proposed successor even when b is false. *)
Theorem scp_pair_packets:
  scp_answer (SOReturn (SOPair SOBool SONat) (SOExpr 0 terms)) g s b u <=>
  LIST_REL (rs_operand (so_env (scp_inputs g s) []))
    (MAP (so_lower 11) terms) [if b then 1 else 0;u]
Proof
  qabbrev_tac `cells = scp_inputs g s` >>
  `LENGTH cells = 11` by simp[Abbr`cells`,scp_inputs_def] >>
  mp_tac (Q.INST [`cells` |-> `cells`, `rows` |-> `[]`, `need` |-> `0`,
      `A` |-> `SOPair SOBool SONat`, `ts` |-> `terms`,
      `arg` |-> `npair (if b then 1 else 0) u`] soe_typed_argument) >>
  Cases_on `b` >>
  simp[scp_answer_def,GSYM soe_program_exact,so_run_with_def,AllCaseEqs(),
       Abbr`cells`,scp_inputs_def,so_value_def,so_leaves_def]
QED

Definition scp_walk_def:
  scp_walk p s [] = SOME s /\
  scp_walk p s (g::gs) = OPTION_BIND (scp_step p g s) (λu. scp_walk p u gs)
End

(* The cuts list contains exactly one receiver state after each grant. *)
Definition scp_path_def:
  (scp_path p s [] cuts t <=> cuts = [] /\ t = s) /\
  (scp_path p s (g::gs) cuts t <=>
    ?u us. cuts = u::us /\ scp_answer p g s T u /\ scp_path p u gs us t)
End

Theorem scp_granted_trace:
  !gs s t. scp_walk p s gs = SOME t <=> ?cuts. scp_path p s gs cuts t
Proof
  Induct >> simp[scp_walk_def,scp_path_def,OPTION_BIND_SOME,scp_step_exact] >>
  metis_tac[]
QED
Theorem scp_cuts_unique:
  !gs s xs t ys u. scp_path p s gs xs t /\ scp_path p s gs ys u ==>
    xs = ys /\ t = u
Proof
  Induct >> simp[scp_path_def,GSYM scp_step_exact] >> metis_tac[SOME_11]
QED
Theorem scp_walk_append:
  !xs s ys. scp_walk p s (xs ++ ys) = OPTION_BIND (scp_walk p s xs) (λu. scp_walk p u ys)
Proof
  Induct >> simp[scp_walk_def] >> rpt gen_tac >> Cases_on `scp_step p h s` >> simp[]
QED
Theorem scp_at_cut:
  scp_walk p s gs = SOME t <=>
    ?m. scp_walk p s (TAKE i gs) = SOME m /\ scp_walk p m (DROP i gs) = SOME t
Proof
  mp_tac (Q.SPECL [`TAKE i gs`,`s`,`DROP i gs`] scp_walk_append) >>
  simp[TAKE_DROP,OPTION_BIND_SOME] >> metis_tac[]
QED

(* A failed scan identifies an actual first unpaid grant. Its preceding
   prefix is executable and fixes the state at which the grant was refused.
   This also accounts for malformed or incomplete policy computations. *)
Theorem scp_first_refusal:
  !gs s. scp_walk p s gs = NONE <=>
    ?xs g ys m. gs = xs ++ g::ys /\ scp_walk p s xs = SOME m /\ scp_step p g m = NONE
Proof
  Induct >- simp[scp_walk_def] >>
  rpt gen_tac >> eq_tac
  >- (Cases_on `scp_step p h s` >> simp[scp_walk_def]
      >- (qexistsl_tac [`[]`,`h`,`gs`,`s`] >> simp[scp_walk_def]) >>
      strip_tac >>
      qexistsl_tac [`h::xs`,`g`,`ys`,`m`] >> simp[scp_walk_def]) >>
  strip_tac >> qpat_x_assum `h::gs = _` SUBST1_TAC >> simp[scp_walk_append,scp_walk_def]
QED

Definition scp_commit_def:
  scp_commit p s gs = case scp_walk p s gs of NONE => s | SOME u => u
End
Theorem scp_rollback:
  scp_walk p s prefix = SOME m /\ scp_answer p g m F candidate ==>
    scp_step p g m = NONE /\ scp_walk p s (prefix ++ g::suffix) = NONE /\
    scp_commit p s (prefix ++ g::suffix) = s
Proof
  strip_tac >>
  `scp_step p g m = NONE` by metis_tac[scp_refusal] >>
  simp[scp_walk_append,scp_walk_def,scp_commit_def]
QED

(* A reset state can replace a saved one exactly when the policy accepts
   the same future inputs there. The observer in this theorem sees refusal
   or success. A richer observer can also inspect the states in scp_path. *)
Definition scp_viable_def:
  scp_viable p s u <=> !gs. IS_SOME (scp_walk p s gs) <=> IS_SOME (scp_walk p u gs)
End
Theorem scp_restart_criterion:
  scp_walk p s prefix = SOME m ==>
    ((!suffix. IS_SOME (scp_walk p s (prefix ++ suffix)) <=>
               IS_SOME (scp_walk p restart suffix)) <=> scp_viable p m restart)
Proof simp[scp_viable_def,scp_walk_append]
QED

(* The receiver authorizes one grant only. The underlying worker also
   computes the tentative next value on refusal. *)
Definition scp_once_def:
  scp_once = SOReturn (SOPair SOBool SONat) (SOExpr 0
    [SOEq (SOCell 10) (SOLit 0); SOAdd (SOCell 10) (SOLit 1)])
End
Theorem scp_once_decision:
  scp_answer scp_once g s (s = 0) (s + 1)
Proof
  simp[scp_answer_def,scp_once_def,so_run_def,so_run_with_def,so_read_def,
       scp_inputs_def,so_terms_def,so_lower_def,interpret_def,read_field_def,
       safe_index_def,so_env_def,so_cell_def,so_one_def,so_take_def] >>
  Cases_on `s = 0` >> simp[]
QED
Theorem scp_no_blind_reset:
  scp_walk scp_once 0 [g] = SOME 1 /\ scp_walk scp_once 0 [h] = SOME 1 /\
  scp_answer scp_once h 1 F 2 /\ scp_walk scp_once 0 [g;h] = NONE /\
  scp_commit scp_once 0 [g;h] = 0 /\ ~scp_viable scp_once 1 0
Proof
  `!a. scp_answer scp_once a 0 T 1 /\ scp_answer scp_once a 1 F 2` by
    (gen_tac >> mp_tac (Q.INST [`g` |-> `a`, `s` |-> `0`] scp_once_decision) >>
     mp_tac (Q.INST [`g` |-> `a`, `s` |-> `1`] scp_once_decision) >> simp[]) >>
  `!a. scp_step scp_once a 0 = SOME 1 /\ scp_step scp_once a 1 = NONE` by
    metis_tac[scp_step_exact,scp_refusal] >>
  simp[scp_walk_def,scp_commit_def,scp_viable_def] >>
  qexists_tac `[h]` >> simp[scp_walk_def]
QED
