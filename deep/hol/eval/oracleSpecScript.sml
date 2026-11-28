(*
  E2 (answered call) and E3: the tree itree_of_sem, read off the big-step
  semantics by probing it with list oracles, satisfies the three-clause
  characterisation that upstream proves for itree_of
  (alt_semanticsTheory.itree_semantics), for every list oracle and with no
  hypothesis on eval_state.  So it is the interaction tree of a program that
  uses Eval.
*)
Theory oracleSpec
Ancestors
  ffi semanticPrimitives semanticPrimitivesProps evaluate evaluateProps
  semantics semanticsProps lprefix_lub llist
  itree itree_semantics itree_semanticsProps
  oracleContinuity oracleConsumed oracleSemantics oracleItree
Libs
  preamble

Overload starve[local] =
  “λn conf ws. Rerr (Rabort (Rffi_error (Final_event n conf ws FFI_diverged)))”

Theorem lorc_apply[local] =
  SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE lorc_def]
    ``lorc name l ws1 ws2``;

(* ---------- clocks ---------- *)

(* a run that did not time out has seen every event of every other clock *)
Theorem epwc_events_le:
  evaluate_prog_with_clock st env k' prog = (f', r') ∧
  r' ≠ Rerr (Rabort Rtimeout_error) ⇒
  (FST (evaluate_prog_with_clock st env k prog)).io_events ≼ f'.io_events
Proof
  rw[evaluate_prog_with_clock_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  Cases_on `k ≤ k'`
  >- (
    qspecl_then [`k`,`k'`,`st`,`env`,`prog`] mp_tac
      evaluate_decs_ffi_mono_clock >>
    simp[io_events_mono_def]) >>
  qspecl_then [`st with clock := k'`,`env`,`prog`] mp_tac
    evaluate_decs_add_to_clock >>
  simp[] >> disch_then (qspec_then `k - k'` mp_tac) >> simp[] >>
  `k - k' + k' = k` by decide_tac >> simp[] >> strip_tac >> gvs[]
QED

(* ---------- E2: a starved run whose call is answered ---------- *)

Theorem semantics_prog_starved_answer:
  starved_at st env prog l (n,conf,ws) io ∧ refusal ext ws = NONE ∧
  semantics_prog (st with ffi := lffi (l ++ ext)) env prog b ⇒
  (∀out io'. b = Terminate out io' ⇒
     io ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))] ≼ io') ∧
  (∀t. b = Diverge t ⇒
     LPREFIX (fromList (io ++ [IO_event n conf (ZIP (ws, OUTR (HD ext)))])) t)
Proof
  simp[starved_at_def] >> strip_tac >>
  drule_all epwc_starved >> disch_then (qspec_then `ext` mp_tac) >>
  simp[] >> strip_tac >>
  conj_tac >> rpt strip_tac >> gvs[semantics_prog_def]
  >- (
    `r ≠ Rerr (Rabort Rtimeout_error)` by (strip_tac >> gvs[]) >>
    drule_all epwc_events_le >> disch_then (qspec_then `k` assume_tac) >>
    metis_tac[IS_PREFIX_TRANS]) >>
  gvs[lprefix_lub_def, PULL_EXISTS] >>
  first_x_assum (qspec_then `k` assume_tac) >>
  irule LPREFIX_TRANS >> first_x_assum (irule_at Any) >>
  simp[LPREFIX_fromList, from_toList]
QED

Theorem semantics_prog_starved_answer_goal_holds:
  semantics_prog_starved_answer_goal st
Proof
  rw[semantics_prog_starved_answer_goal_def] >>
  drule_all semantics_prog_starved_answer >> simp[]
QED

(* ---------- an FFI error at the end of the list is starvation ---------- *)

Definition fin_ok_def:
  fin_ok (s':(ffi_outcome + word8 list) list semanticPrimitives$state, r:(α,v) semanticPrimitives$result) ⇔
    s'.ffi.oracle = lorc ∧
    ∀n conf ws out.
      r = Rerr (Rabort (Rffi_error (Final_event n conf ws out))) ∧
      s'.ffi.ffi_state = [] ⇒ out = FFI_diverged
End

Theorem do_app_fin:
  do_app (refs, f) op vs = SOME ((refs', f'), r) ∧ f.oracle = lorc ⇒
  f'.oracle = lorc ∧
  ∀n conf ws out.
    r = Rerr (Rabort (Rffi_error (Final_event n conf ws out))) ∧
    f'.ffi_state = [] ⇒ out = FFI_diverged
Proof
  strip_tac >>
  `f'.oracle = lorc` by (
    imp_res_tac do_app_call_FFI_rel >>
    imp_res_tac RTC_call_FFI_rel_consts >> gvs[]) >>
  simp[] >>
  reverse (Cases_on `∃m. op = FFI m`)
  >- (
    qpat_x_assum `do_app _ _ _ = _`
      (strip_assume_tac o REWRITE_RULE [do_app_cases]) >>
    gvs[semanticPrimitivesTheory.thunk_op_def, AllCaseEqs()] >>
    TRY (pairarg_tac >> gvs[])) >>
  gvs[] >>
  qpat_x_assum `do_app _ _ _ = _` mp_tac >>
  simp[semanticPrimitivesTheory.do_app_def] >>
  rpt (TOP_CASE_TAC >> gvs[]) >>
  rpt strip_tac >> gvs[] >>
  gvs[call_FFI_def, AllCaseEqs(), lorc_apply]
QED

Theorem evaluate_fin:
  (∀(s:(ffi_outcome + word8 list) list semanticPrimitives$state) env es s' r.
     evaluate s env es = (s', r) ∧ s.ffi.oracle = lorc ⇒ fin_ok (s', r)) ∧
  (∀(s:(ffi_outcome + word8 list) list semanticPrimitives$state) env v pes errv s' r.
     evaluate_match s env v pes errv = (s', r) ∧ s.ffi.oracle = lorc ⇒
     fin_ok (s', r)) ∧
  (∀(s:(ffi_outcome + word8 list) list semanticPrimitives$state) env ds s' r.
     evaluate_decs s env ds = (s', r) ∧ s.ffi.oracle = lorc ⇒ fin_ok (s', r))
Proof
  ho_match_mp_tac full_evaluate_ind >> rpt conj_tac >>
  rpt strip_tac >>
  qpat_x_assum `_ = (s', r)` mp_tac >>
  ONCE_REWRITE_TAC[full_evaluate_def] >> strip_tac >>
  gvs[AllCaseEqs(), dec_clock_def, do_eval_res_def, combine_dec_result_def,
      fin_ok_def] >>
  TRY (drule_all do_app_fin >> strip_tac >> gvs[] >>
       Cases_on `r'` >> gvs[] >> NO_TAC) >>
  rpt (TOP_CASE_TAC >> gvs[])
QED

(* ---------- what a run on a list consumes ---------- *)

Theorem epwc_consumed:
  evaluate_prog_with_clock (st with ffi := lffi l) env k prog = (f, r) ⇒
  f.oracle = lorc ∧
  ∃used. l = MAP INR used ++ f.ffi_state ∧ LENGTH f.io_events = LENGTH used
Proof
  rw[evaluate_prog_with_clock_def] >> pairarg_tac >> gvs[] >>
  drule evaluate_decs_lorc_consumed >> simp[lffi_def] >> strip_tac >>
  drule (cj 3 evaluate_fin) >> simp[lffi_def, fin_ok_def] >>
  metis_tac[]
QED

Theorem epwc_fin:
  evaluate_prog_with_clock (st with ffi := lffi l) env k prog =
    (f, Rerr (Rabort (Rffi_error (Final_event n conf ws out)))) ∧
  f.ffi_state = [] ⇒ out = FFI_diverged
Proof
  rw[evaluate_prog_with_clock_def] >> pairarg_tac >> gvs[] >>
  drule (cj 3 evaluate_fin) >> simp[lffi_def, fin_ok_def]
QED

(* ---------- lazy-list facts ---------- *)

Theorem lprefix_lub_sing:
  lprefix_lub {x} t ⇔ t = x
Proof
  rw[lprefix_lub_def] >> eq_tac >> rw[] >>
  irule LPREFIX_ANTISYM >> simp[]
QED

Theorem LPREFIX_fromList_both:
  LPREFIX (fromList a) t ∧ LPREFIX (fromList b) t ∧ LENGTH a ≤ LENGTH b ⇒
  a ≼ b
Proof
  rw[LPREFIX_fromList] >> Cases_on `toList t` >> gvs[]
  >- (
    qspecl_then [`LENGTH b`,`t`,`b`,`LENGTH a`] mp_tac
      (Q.GENL [`n`,`ll`,`l`,`m`] LTAKE_TAKE_LESS) >>
    simp[] >> strip_tac >>
    simp[IS_PREFIX_EQ_TAKE] >> qexists_tac `LENGTH a` >> simp[]) >>
  `a ≼ b ∨ b ≼ a` by metis_tac[prefixes_is_prefix_total] >> simp[] >>
  imp_res_tac IS_PREFIX_LENGTH >>
  `LENGTH b = LENGTH a` by decide_tac >>
  `b = a` by metis_tac[IS_PREFIX_LENGTH_ANTI] >> simp[]
QED

(* adding to a chain an element below one of its members keeps the lub *)
Theorem lprefix_lub_insert:
  b ∈ ls ∧ LPREFIX a b ⇒ (lprefix_lub (a INSERT ls) t ⇔ lprefix_lub ls t)
Proof
  rw[lprefix_lub_def] >> eq_tac >> rw[] >> gvs[] >>
  metis_tac[LPREFIX_TRANS]
QED

(* ---------- the nodes of the tree, and the paths that reach them ---------- *)

Definition node_def:
  node st env prog rs = cml_itree_unfold_err (sem_step st env prog) rs
End

Theorem itree_of_sem_node:
  itree_of_sem st env prog = node st env prog []
Proof
  rw[itree_of_sem_def, node_def]
QED

Theorem node_thm:
  semantics_prog (st with ffi := lffi (MAP INR rs)) env prog b ⇒
  node st env prog rs =
    case b of
    | Terminate Success _ => Ret Termination
    | Terminate Resource_limit_hit _ => Ret Error
    | Terminate (FFI_outcome (Final_event n conf ws out)) _ =>
        Vis (n,conf,ws)
          (λa. case a of
               | INL x => Ret (FinalFFI (n,conf,ws) x)
               | INR y =>
                   if LENGTH ws = LENGTH y then node st env prog (rs ++ [y])
                   else Ret (FinalFFI (n,conf,ws) FFI_failed))
    | Diverge _ => Div
    | Fail => Ret Error
Proof
  rw[probe_thm] >> simp[node_def] >>
  simp[Once cml_itree_unfold_err, sem_step_def] >>
  rpt (CASE_TAC >> gvs[])
QED

(* rs is a list of replies the program actually asks for one after the
   other, and io is the list of events they produce *)
Inductive path:
  (∀st env prog. path st env prog [] []) ∧
  (∀st env prog rs io n conf ws y.
     path st env prog rs io ∧
     starved_at st env prog (MAP INR rs) (n,conf,ws) io ∧
     LENGTH y = LENGTH ws ⇒
     path st env prog (rs ++ [y]) (io ++ [IO_event n conf (ZIP (ws,y))]))
End

Theorem path_length:
  ∀st env prog rs io. path st env prog rs io ⇒ LENGTH io = LENGTH rs
Proof
  ho_match_mp_tac path_ind >> rw[]
QED

(* every behaviour on exactly the replies rs has at least the events io *)
Theorem path_lower:
  path st env prog rs io ∧
  semantics_prog (st with ffi := lffi (MAP INR rs)) env prog b ⇒
  (∀out io'. b = Terminate out io' ⇒ io ≼ io') ∧
  (∀t. b = Diverge t ⇒ LPREFIX (fromList io) t)
Proof
  simp[Once path_cases] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`l`|->`MAP INR rs'`, `ext`|->`[INR y]`, `io`|->`io'`]
            semantics_prog_starved_answer) >>
  simp[refusal_def]
QED

(* ... and no more: the behaviour on exactly rs is one of four *)
Theorem path_behaviour:
  path st env prog rs io ∧
  semantics_prog (st with ffi := lffi (MAP INR rs)) env prog b ⇒
  b = Terminate Success io ∨ b = Fail ∨ b = Diverge (fromList io) ∨
  ∃n conf ws.
    b = Terminate (FFI_outcome (Final_event n conf ws FFI_diverged)) io ∧
    starved_at st env prog (MAP INR rs) (n,conf,ws) io
Proof
  strip_tac >> drule_all path_lower >> strip_tac >>
  imp_res_tac path_length >>
  Cases_on `b` >> gvs[]
  >- ( (* Diverge: the lub of event lists no longer than io, above io *)
    gvs[semantics_prog_def, lprefix_lub_def, PULL_EXISTS] >>
    irule LPREFIX_ANTISYM >> simp[] >>
    first_x_assum irule >> rw[] >>
    simp[LPREFIX_fromList, from_toList] >>
    Cases_on `evaluate_prog_with_clock (st with ffi := lffi (MAP INR rs)) env
                k prog` >>
    `LPREFIX (fromList q.io_events) l` by
      (first_x_assum (qspec_then `k` mp_tac) >> simp[]) >>
    drule epwc_consumed >> strip_tac >>
    `LENGTH (MAP INR rs : (ffi_outcome + word8 list) list) =
     LENGTH (MAP INR used ++ q.ffi_state : (ffi_outcome + word8 list) list)`
      by metis_tac[] >>
    `LENGTH q.io_events ≤ LENGTH io` by fs[] >>
    simp[] >> metis_tac[LPREFIX_fromList_both]) >>
  (* Terminate: all of rs was consumed, so an FFI error is starvation *)
  gvs[semantics_prog_def] >>
  drule epwc_consumed >> strip_tac >>
  `LENGTH (MAP INR rs : (ffi_outcome + word8 list) list) =
   LENGTH (MAP INR used ++ ffi.ffi_state : (ffi_outcome + word8 list) list)`
    by metis_tac[] >>
  imp_res_tac IS_PREFIX_LENGTH >>
  `LENGTH ffi.io_events = LENGTH io ∧ ffi.ffi_state = []` by
    (fs[] >> Cases_on `ffi.ffi_state` >> fs[]) >>
  `ffi.io_events = io` by metis_tac[IS_PREFIX_LENGTH_ANTI] >>
  Cases_on `r` >> gvs[] >>
  rename1 `Rerr e` >> Cases_on `e` >> gvs[] >>
  rename1 `Rabort a` >> Cases_on `a` >> gvs[] >>
  rename1 `Rffi_error fe` >> Cases_on `fe` >> gvs[] >>
  drule_all epwc_fin >> strip_tac >> gvs[] >>
  simp[starved_at_def] >> metis_tac[]
QED

(* ---------- the three clauses, at a node ---------- *)

(* upstream's characterisation (alt_semanticsTheory.itree_semantics) of the
   run on the entries l ++ xs by the tree t read against xs, where the
   entries l have already produced the events io *)
Definition spec3_def:
  spec3 st env prog l io t xs ⇔
    (∀outcome io_list.
       semantics_prog (st with ffi := lffi (l ++ xs)) env prog
         (Terminate outcome io_list) ⇔
       ∃n io' res.
         trace_prefix n (lorc, xs) t = (io', SOME res) ∧
         io_list = io ++ io' ∧
         if outcome = Success then res = Termination
         else ∃s conf ws f.
                outcome = FFI_outcome (Final_event s conf ws f) ∧
                res = FinalFFI (s,conf,ws) f) ∧
    (∀io_trace.
       semantics_prog (st with ffi := lffi (l ++ xs)) env prog
         (Diverge io_trace) ⇔
       (∀n. ∃io'. trace_prefix n (lorc, xs) t = (io', NONE)) ∧
       lprefix_lub
         { fromList (io ++ io') | io' |
           ∃n res. trace_prefix n (lorc, xs) t = (io', res) }
         io_trace) ∧
    (semantics_prog (st with ffi := lffi (l ++ xs)) env prog Fail ⇔
     ∃n io'. trace_prefix n (lorc, xs) t = (io', SOME Error))
End

Theorem sem_det_eq[local]:
  semantics_prog s e p b ⇒ (semantics_prog s e p b' ⇔ b' = b)
Proof
  metis_tac[semantics_prog_deterministic]
QED

(* a tree that stops after c steps with result res, without events *)
Theorem spec3_stop:
  semantics_prog (st with ffi := lffi (l ++ xs)) env prog b ∧
  (∀m. trace_prefix m (lorc, xs) t =
       if m < c then ([], NONE) else ([], SOME res)) ∧
  (b = Terminate Success io ∧ res = Termination ∨
   b = Fail ∧ res = Error ∨
   ∃n conf ws out.
     b = Terminate (FFI_outcome (Final_event n conf ws out)) io ∧
     res = FinalFFI (n,conf,ws) out) ⇒
  spec3 st env prog l io t xs
Proof
  strip_tac >> drule sem_det_eq >> strip_tac >>
  asm_simp_tac (srw_ss()) [spec3_def] >> rpt conj_tac >> rpt gen_tac >>
  TRY (qexists_tac `c` >> simp[] >> NO_TAC) >>
  TRY eq_tac >> rw[] >> gvs[AllCaseEqs()] >>
  TRY (qexists_tac `c` >> simp[] >> NO_TAC) >>
  disj1_tac >> qexists_tac `c` >> simp[]
QED

Theorem spec3_div:
  semantics_prog (st with ffi := lffi (l ++ xs)) env prog
    (Diverge (fromList io)) ∧
  (∀m. trace_prefix m (lorc, xs) t = ([], NONE)) ⇒
  spec3 st env prog l io t xs
Proof
  strip_tac >> drule sem_det_eq >> strip_tac >>
  `{fromList (io ++ io') | io' |
    ∃n res. trace_prefix n (lorc,xs) t = (io',res)} = {fromList io}` by
    (asm_simp_tac (srw_ss()) [EXTENSION] >> rw[] >> eq_tac >> rw[]) >>
  asm_simp_tac (srw_ss()) [spec3_def, lprefix_lub_sing] >> metis_tac[]
QED

(* a tree whose first call is answered by the head of the oracle list *)
Theorem answer_traces[local]:
  trace_prefix 0 (lorc, INR y::xs) t = ([], NONE) ∧
  (∀m. trace_prefix (SUC m) (lorc, INR y::xs) t =
       (ev :: FST (trace_prefix m (lorc, xs) t'),
        SND (trace_prefix m (lorc, xs) t'))) ⇒
  {fromList (io ++ io') | io' |
   ∃n res. trace_prefix n (lorc,INR y::xs) t = (io',res)} =
  fromList io INSERT
  {fromList (io ++ [ev] ++ io') | io' |
   ∃n res. trace_prefix n (lorc,xs) t' = (io',res)}
Proof
  strip_tac >> rw[EXTENSION] >> eq_tac >> rw[]
  >- (Cases_on `n` >> gvs[] >> TRY disj2_tac >>
      TRY (qexists_tac `FST (trace_prefix n' (lorc,xs) t')`) >> simp[] >>
      metis_tac[PAIR])
  >- (qexists_tac `[]` >> simp[] >> qexists_tac `0` >> simp[])
  >- (qexists_tac `ev::io'` >> simp[] >>
      qexists_tac `SUC n` >> simp[])
QED

Theorem spec3_answer:
  spec3 st env prog (l ++ [INR y]) (io ++ [ev]) t' xs ∧
  trace_prefix 0 (lorc, INR y::xs) t = ([], NONE) ∧
  (∀m. trace_prefix (SUC m) (lorc, INR y::xs) t =
       (ev :: FST (trace_prefix m (lorc, xs) t'),
        SND (trace_prefix m (lorc, xs) t'))) ⇒
  spec3 st env prog l io t (INR y::xs)
Proof
  strip_tac >>
  `l ++ [INR y] ++ xs = l ++ INR y::xs` by
    REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
  qpat_x_assum `spec3 _ _ _ _ _ _ _` mp_tac >>
  ASM_REWRITE_TAC [spec3_def] >> strip_tac >>
  ASM_REWRITE_TAC [] >>
  rpt (first_x_assum (fn th =>
    if can (find_term (same_const ``semantics_prog``)) (concl th)
    then kall_tac th else NO_TAC)) >>
  pop_assum kall_tac >>
  rpt conj_tac >> rpt gen_tac
  >- (
    eq_tac >> strip_tac
    >- (qexists_tac `SUC n` >> asm_simp_tac (srw_ss()) [] >> metis_tac[])
    >- (Cases_on `n` >> gvs[] >>
        qexists_tac `n'` >> Cases_on `trace_prefix n' (lorc,xs) t'` >>
        gvs[] >> metis_tac[]))
  >- (
    `(∀n. ∃io'. trace_prefix n (lorc,INR y::xs) t = (io',NONE)) ⇔
     (∀n. ∃io'. trace_prefix n (lorc,xs) t' = (io',NONE))` by (
      eq_tac >> rpt strip_tac
      >- (first_x_assum (qspec_then `SUC n` mp_tac) >>
          asm_simp_tac (srw_ss()) [] >>
          Cases_on `trace_prefix n (lorc,xs) t'` >> simp[])
      >- (Cases_on `n` >> asm_simp_tac (srw_ss()) [] >>
          first_x_assum (qspec_then `n'` strip_assume_tac) >>
          asm_simp_tac (srw_ss()) [])) >>
    drule_all answer_traces >>
    disch_then (qspec_then `io` assume_tac) >>
    `fromList (io ++ [ev]) ∈
       {fromList (io ++ [ev] ++ io') | io' |
        ∃n res. trace_prefix n (lorc,xs) t' = (io',res)} ∧
     LPREFIX (fromList io) (fromList (io ++ [ev]))` by (
      simp[LPREFIX_fromList, from_toList] >>
      qexists_tac `0` >> simp[trace_prefix_def]) >>
    drule_all lprefix_lub_insert >> strip_tac >>
    asm_simp_tac std_ss [])
  >- (
    eq_tac >> strip_tac
    >- (qexists_tac `SUC n` >> asm_simp_tac (srw_ss()) [])
    >- (Cases_on `n` >> gvs[] >>
        qexists_tac `n'` >> Cases_on `trace_prefix n' (lorc,xs) t'` >>
        gvs[]))
QED

(* ---------- E3 ---------- *)

Theorem trace_prefix_Ret[local]:
  trace_prefix m (lorc, xs) (Ret r) = if m < 1 then ([], NONE) else ([], SOME r)
Proof
  Cases_on `m` >> simp[trace_prefix_def]
QED

Theorem trace_prefix_Div[local]:
  trace_prefix m (lorc, xs) Div = ([], NONE)
Proof
  Cases_on `m` >> simp[trace_prefix_def]
QED

fun stop_tac b res =
  irule (Q.INST [`b`|->b, `c`|->`1`, `res`|->res] spec3_stop) >>
  simp[trace_prefix_Ret] >>
  TRY (irule semantics_prog_lext >> simp[settled_def]);
val div_tac =
  irule spec3_div >> simp[trace_prefix_Div] >>
  TRY (irule semantics_prog_lext >> simp[settled_def]);

Theorem node_spec3:
  ∀xs rs io.
    path st env prog rs io ⇒
    spec3 st env prog (MAP INR rs) io (node st env prog rs) xs
Proof
  Induct >> rpt strip_tac >>
  qspecl_then [`st with ffi := lffi (MAP INR rs)`,`env`,`prog`]
    strip_assume_tac semantics_prog_total >>
  drule_all path_behaviour >> strip_tac >> gvs[] >>
  drule node_thm >> simp[] >> disch_then kall_tac >>
  (* a settled behaviour is unchanged by the remaining entries *)
  TRY (stop_tac `Terminate Success io` `Termination` >> NO_TAC) >>
  TRY (stop_tac `Fail` `Error` >> NO_TAC) >>
  TRY (div_tac >> NO_TAC)
  >- ( (* starved, and the list is over *)
    irule (Q.INST
      [`b`|->`Terminate (FFI_outcome (Final_event n conf ws FFI_diverged)) io`,
       `c`|->`2`, `res`|->`FinalFFI (n,conf,ws) FFI_diverged`] spec3_stop) >>
    simp[] >> first_assum (irule_at (Pos last)) >> gen_tac >>
    Cases_on `m` >> simp[trace_prefix_def, lorc_apply, trace_prefix_Ret] >>
    rw[]) >>
  (* starved, and there is a next entry *)
  Cases_on `refusal (h::xs) ws`
  >- ( (* it answers the call *)
    Cases_on `h` >> gvs[refusal_def, AllCaseEqs()] >>
    rename1 `LENGTH y = LENGTH ws` >>
    `path st env prog (rs ++ [y]) (io ++ [IO_event n conf (ZIP (ws,y))])` by
      (irule (cj 2 path_rules) >> simp[]) >>
    first_x_assum drule >> strip_tac >>
    irule (Q.INST [`t'`|->`node st env prog (rs ++ [y])`,
                   `ev`|->`IO_event n conf (ZIP (ws,y))`] spec3_answer) >>
    gvs[trace_prefix_def, lorc_apply, UNCURRY] >>
    first_assum (irule_at (Pos last)) >> simp[]) >>
  (* it refuses the call *)
  rename1 `refusal _ _ = SOME out` >>
  drule_all semantics_prog_starved_refuse >> strip_tac >>
  irule (Q.INST
    [`b`|->`Terminate (FFI_outcome (Final_event n conf ws out)) io`,
     `c`|->`2`, `res`|->`FinalFFI (n,conf,ws) out`] spec3_stop) >>
  simp[] >> first_assum (irule_at (Pos last)) >> gen_tac >>
  Cases_on `m` >> simp[trace_prefix_def] >>
  Cases_on `h` >>
  gvs[refusal_def, AllCaseEqs(), lorc_apply, trace_prefix_Ret, UNCURRY] >>
  rw[]
QED

(* E3: the tree read off the big-step semantics has upstream's three-clause
   characterisation, for every list oracle, whatever eval_state is *)
Theorem itree_of_sem_spec:
  ∀st env prog. itree_of_sem_spec_goal st env prog
Proof
  rw[itree_of_sem_spec_goal_def, itree_of_sem_node] >>
  qspecl_then [`xs`,`[]`,`[]`] mp_tac node_spec3 >>
  simp[Once path_cases, spec3_def]
QED
