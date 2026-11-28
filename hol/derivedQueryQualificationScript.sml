Theory derivedQueryQualification
Ancestors
 derivedQueryRanked derivedQueryLexical
 scopedOperationProgram frontierReplay frontierObservation numpair arithmetic list option sum pair

(* Qualify operation slots throughout the authored term, including suspended
   tails. Input binders, scalar expressions, and receipt selectors are local. *)
Definition dqq_program_def:
  dqq_program f (SOReturn A e) = SOReturn A e /\
  dqq_program f (SOBranch e l r) = SOBranch e (dqq_program f l) (dqq_program f r) /\
  dqq_program f (SOPerform opid A B e p) = SOPerform (f opid) A B e (dqq_program f p)
End

Definition dqq_cursor_def:
  dqq_cursor f SOFault = SOFault /\
  dqq_cursor f (SOValue B x) = SOValue B x /\
  dqq_cursor f (SORequest opid A B arg cells rows p) =
     SORequest (f opid) A B arg cells rows (dqq_program f p)
End

Theorem dqq_capture:
  !p d start n. so_capture d start n (dqq_program f p) = dqq_program f (so_capture d start n p)
Proof Induct >> simp[so_capture_def,dqq_program_def]
QED

Theorem dqq_source:
  !eval cells rows replies p.
    so_run_with eval cells rows replies (dqq_program f p) =
    dqq_cursor f (so_run_with eval cells rows replies p)
Proof
  recInduct so_run_with_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `replies` >> simp[dqq_program_def,so_run_with_def,dqq_cursor_def] >>
      BasicProvers.every_case_tac >> simp[dqq_cursor_def])
  >- (Cases_on `so_read eval cells rows b` >> simp[dqq_program_def,so_run_with_def,dqq_cursor_def] >>
      Cases_on `x` >> simp[dqq_cursor_def] >> Cases_on `t` >> simp[dqq_cursor_def] >>
      Cases_on `h=0` >> simp[dqq_cursor_def] >> Cases_on `h=1` >> simp[dqq_cursor_def]) >>
  Cases_on `OPTION_BIND (so_read eval cells rows ts) (so_one A)` >>
  simp[dqq_program_def,so_run_with_def,dqq_cursor_def] >>
  Cases_on `replies` >> simp[dqq_cursor_def] >> PairCases_on `h` >>
  Cases_on `so_value B h0` >> simp[dqq_cursor_def,dqq_capture]
QED

Definition dqq_key_def:
  dqq_key f (opid,A,B,arg) = (f opid,A,B,arg)
End

Theorem dqq_step:
  dql_step eval (dqq_cursor name s) =
  case dql_step eval s of INL r => INL r |
     INR (q,k) => INR (dqq_key name q,dqq_cursor name o k)
Proof
  Cases_on `s` >> simp[dql_step_def,dqq_cursor_def] >>
  IF_CASES_TAC >> simp[dqq_key_def,FUN_EQ_THM] >>
  rw[] >> simp[dqq_capture,dqq_source,dqq_cursor_def]
QED

Theorem dqq_walk:
  !n s. af_walk (dql_step eval) physical n (dqq_cursor name s) =
    let (t,u) = af_walk (dql_step eval) (physical o dqq_key name) n s
    in (dqr_tape (dqq_key name) t,dqq_cursor name u)
Proof
  Induct >- simp[af_walk_def,dqr_tape_def] >>
  gen_tac >> Cases_on `dql_step eval s` >- simp[af_walk_def,af_transition_def,dqq_step,dqr_tape_def] >>
  Cases_on `y` >> rename1 `INR (key,k)` >> Cases_on `physical (dqq_key name key)` >>
  simp[af_walk_def,af_transition_def,dqq_step,dqr_tape_def] >>
  Cases_on `af_walk (dql_step eval) (physical o dqq_key name) n (k x)` >> simp[]
QED

Definition dqq_name_def:
  dqq_name primitive distance alias = npair (if primitive alias then 0 else SUC (SUC distance)) alias
End

Definition dqq_unpack_def:
  dqq_unpack (slot,A,B,arg) =
    if nfst slot = 0 then INL (nsnd slot,A,B,arg)
    else INR (PRE (nfst slot),(nsnd slot,A,B,arg))
End

Triviality dqq_route:
  !k. dqq_unpack (dqq_key (dqq_name primitive distance) k) =
    dqr_import (primitive o FST) distance k
Proof
  gen_tac >> PairCases_on `k` >> Cases_on `primitive k0` >>
  simp[dqq_unpack_def,dqq_key_def,dqq_name_def,dqr_import_def]
QED

Triviality dqq_tape_logical:
  !t. dqr_tape (dqq_key nsnd) (dqr_tape (dqq_key (dqq_name prim d)) t) = t
Proof
  Induct >- simp[dqr_tape_def] >> gen_tac >> PairCases_on `h` >>
  fs[dqr_tape_def,dqq_key_def,dqq_name_def]
QED

Definition dqq_entry_def:
  dqq_entry eval methods (alias,A,B,arg) =
    so_run_with eval (so_leaves A arg) [] [] (methods alias)
End

Triviality dqq_source_entry:
  !q. dqq_entry eval (λop. dqq_program name (methods op)) q =
      dqq_cursor name (dqq_entry eval methods q)
Proof gen_tac >> PairCases_on `q` >> simp[dqq_entry_def,dqq_source]
QED

Triviality dqq_finish:
  dqr_finish pub (dql_step eval) (t,dqq_cursor name u) =
  dqr_finish pub (dql_step eval) (t,u)
Proof
  simp[dqr_finish_def,dqq_step] >> Cases_on `dql_step eval u` >> simp[] >>
  PairCases_on `y` >> simp[]
QED

(* Actual program-level renaming over the worker's integer operation slots.
   Physical calls may return ordinary words or words encoding citations. *)
Definition dqq_worker_def:
  dqq_worker eval primitive methods publish budget distance db q =
    let name = dqq_name primitive distance;
        start = dqq_entry eval (λop. dqq_program name (methods op)) q
    in dqr_finish (λt. publish q (dqr_tape (dqq_key nsnd) t)) (dql_step eval)
         (af_walk (dql_step eval) (db o dqq_unpack) (budget q) start)
End

Theorem dqq_worker_refines:
  dqq_worker eval primitive methods publish budget distance physical =
  dqr_compiled (primitive o FST) (λq. dql_step eval) (dqq_entry eval methods)
               publish budget distance physical
Proof
  rw[FUN_EQ_THM,dqq_worker_def,dqq_source_entry,dqq_walk,dqr_lower_body,dqr_eval_def] >>
  `physical o (dqq_unpack o dqq_key (dqq_name primitive distance)) =
    physical o dqr_import (primitive o FST) distance` by simp[FUN_EQ_THM,dqq_route] >>
  asm_rewrite_tac[] >>
  Cases_on `af_walk (dql_step eval) (physical o dqr_import (primitive o FST) distance)
             (budget x) (dqq_entry eval methods x)` >> simp[dqq_finish] >>
  simp[dqr_finish_def,dqq_tape_logical]
QED

(* Result typing is a local publication decision, including at rank zero
   boundaries where there is no resident positive evidence at all. *)
Definition dqq_admit_def:
  dqq_admit (alias,A,B,arg) t NONE = NONE /\
  dqq_admit (alias,A,B,arg) t (SOME (C,x)) =
    if so_value A arg /\ B = C /\ so_value B x then SOME x else NONE
End

Theorem dqq_typed:
  dqq_admit (alias,A,B,arg) t terminal = SOME x <=>
    so_value A arg /\ so_value B x /\ terminal = SOME (B,x)
Proof
  Cases_on `terminal` >> simp[dqq_admit_def] >> PairCases_on `x'` >>
  rw[dqq_admit_def] >> gvs[] >> metis_tac[]
QED

(* Every exposed request consumes part of a finite authored body. *)
Definition dqq_cost_def:
  dqq_cost SOFault = 0 /\ dqq_cost (SOValue A n) = 0 /\
  dqq_cost (SORequest alias A B arg cells rows p) = SUC (so_depth p)
End

Theorem dqq_program_bound:
  !eval cells rows replies p. dqq_cost (so_run_with eval cells rows replies p) <= so_depth p
Proof
  recInduct so_run_with_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `replies` >> simp[so_run_with_def,so_depth_def,dqq_cost_def] >>
      BasicProvers.every_case_tac >> simp[dqq_cost_def])
  >- (Cases_on `so_read eval cells rows b` >> simp[so_run_with_def,so_depth_def,dqq_cost_def] >>
      Cases_on `x` >> simp[dqq_cost_def] >> Cases_on `t` >> simp[dqq_cost_def] >>
      Cases_on `h=0` >> simp[dqq_cost_def] >> Cases_on `h=1` >> simp[dqq_cost_def] >> decide_tac) >>
  Cases_on `OPTION_BIND (so_read eval cells rows ts) (so_one A)` >>
  simp[so_run_with_def,so_depth_def,dqq_cost_def] >>
  Cases_on `replies` >> simp[dqq_cost_def] >> PairCases_on `h` >>
  Cases_on `so_value B h0` >> simp[dqq_cost_def]
QED

Theorem dqq_next_bound:
  af_next (dql_step eval) s key a = SOME v ==> dqq_cost v < dqq_cost s
Proof
  Cases_on `s` >> simp[af_next_def,dql_step_def,dqq_cost_def] >>
  rpt IF_CASES_TAC >> simp[dqq_cost_def] >> rw[] >> gvs[dqq_cost_def] >>
  metis_tac[dqq_program_bound,so_capture_depth,LESS_EQ_IMP_LESS_SUC]
QED

Theorem dqq_trace_bound:
  !t s u. af_run (dql_step eval) db s t u ==> LENGTH t + dqq_cost u <= dqq_cost s
Proof
  Induct >- simp[af_run_def,af_control_def] >>
  Cases >> simp[af_run_cons] >> rpt strip_tac >>
  `dqq_cost v < dqq_cost s` by metis_tac[dqq_next_bound] >>
  `LENGTH t + dqq_cost u <= dqq_cost v` by metis_tac[] >> decide_tac
QED

Definition dqq_budget_def:
  dqq_budget methods q = so_depth (methods (FST q))
End

(* No independent evaluation fuel is needed inside a rank. The actual
   bounds come from the authored source and the recursive call height. *)
Theorem dqq_source_complete:
  dqr_eval (λq. dql_step eval) (dqq_entry eval methods) publish (dqq_budget methods) db q = SOME x <=>
  ?t r. fo_terminal (dql_step eval) db (dqq_entry eval methods q) t r /\
        publish q t r = SOME x
Proof
  simp[dqr_eval_result] >> eq_tac >- metis_tac[] >>
  strip_tac >> qexistsl_tac [`t`,`r`] >> simp[] >>
  fs[fo_terminal_run] >> PairCases_on `q` >> fs[dqq_budget_def,dqq_entry_def] >>
  drule dqq_trace_bound >> metis_tac[dqq_program_bound,LESS_EQ_TRANS,DECIDE ``a + b <= c ==> a <= c``]
QED

Definition dqq_panels_def:
  dqq_panels eval prim facts methods pub 0 i = [] /\
  dqq_panels eval prim facts methods pub (SUC n) i =
    let tail = dqq_panels eval prim facts methods pub n (SUC i)
    in (i,dqq_worker eval prim methods pub (dqq_budget methods) i (dqr_cut facts tail))::tail
End

Theorem dqq_compiled_network:
  !n i. dqq_panels eval prim facts methods pub n i =
        dqr_build (prim o FST) facts (λq. dql_step eval) (dqq_entry eval methods)
                  pub (dqq_budget methods) n i
Proof Induct >> simp[dqq_panels_def,dqr_build_def,dqq_worker_refines]
QED
