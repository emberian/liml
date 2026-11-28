Theory conversionFunctionPoolObservers
Ancestors
  conversionFunctionPackage conversionFunctionRelocation conversionFunctionExecution conversionFunctionExtensionalClock
  conversionFunction conversionFunctionLink conversionFunctionLinkView
  conversionFunctionLinkSyntax conversionSource openImage list option pair sum arithmetic

Definition cfo_event_def:
  cfo_event f (r,op,origin,next) = (cfl_map_ref f r,op,origin,next)
End

Definition cfo_state_def:
  cfo_state f st = st with cf_path := MAP (cfo_event f) st.cf_path
End

Definition cfo_status_def[simp]:
  cfo_status f CFOK = CFOK /\
  cfo_status f (CFNoCut r) = CFNoCut (cfl_map_ref f r) /\
  cfo_status f (CFPaused r op) = CFPaused (cfl_map_ref f r) op /\
  cfo_status f (CFRefused r op w) = CFRefused (cfl_map_ref f r) op w
End

Definition cfo_result_def[simp]:
  cfo_result f (status,st) = (cfo_status f status,cfo_state f st)
End

Theorem cfo_step:
  fcp_embeds f xs ys /\ cfl_valid (LENGTH xs) r ⇒
  cfl_step act ys (cfl_map_ref f r) op (cfo_state f st) =
    cfo_result f (cfl_step act xs r op st)
Proof
  strip_tac >>
  `cfl_lookup st.cf_live ys (cfl_map_ref f r) = cfl_lookup st.cf_live xs r`
    by metis_tac[fcp_lookup] >> simp[cfl_step_def,cfo_state_def] >>
  BasicProvers.every_case_tac >> gvs[cfo_state_def,cfo_event_def,LET_THM]
QED

Theorem cfo_condition:
  fcp_embeds f xs ys /\ cfl_valid (LENGTH xs) r ⇒
  cfl_condition read ys (cfl_map_ref f r) i v (cfo_state f st) =
    cfl_condition read xs r i v st
Proof simp[cfl_condition_def,cfo_state_def] >> metis_tac[fcp_lookup]
QED

Theorem cfo_exec:
  ∀t st. fcp_embeds f xs ys /\ cfl_scoped (LENGTH xs) t ⇒
  cfl_exec rd act ys (cfl_map f t) (cfo_state f st) =
    cfo_result f (cfl_exec rd act xs t st)
Proof
  Induct >> simp[cfl_map_def,cfl_exec_def] >-
    (rpt strip_tac >>
     `cfl_step act ys (cfl_map_ref f c0) a (cfo_state f st) =
      cfo_result f (cfl_step act xs c0 a st)` by metis_tac[cfo_step] >>
     simp[] >> Cases_on `cfl_step act xs c0 a st` >>
     Cases_on `q` >> simp[cfl_bind_def]) >>
  rpt strip_tac >>
  `cfl_condition rd ys (cfl_map_ref f c1) n0 n (cfo_state f st) =
   cfl_condition rd xs c1 n0 n st` by metis_tac[cfo_condition] >>
  simp[] >> Cases_on `cfl_condition rd xs c1 n0 n st` >> simp[] >>
  Cases_on `x` >> simp[]
QED

Definition cfo_seed_def:
  cfo_seed live = <| cf_live := [live]; cf_path := []; cf_fuel := 1 |>
End

(* Even a worker which returns its current frame independent of origin
   reveals the frame it actually selected in the committed clock event. *)
Theorem cfo_probe_exact:
  let probe = CFNext (CFCap i) op CFStop;
      keep = (λ(live:'s) origin op. INR live : 'e + 's);
      st = cfo_seed current
  in (cfl_exec rd keep ys (cfl_map f probe) (cfo_state f st) =
      cfo_result f (cfl_exec rd keep xs probe st)) ⇔
     oi_fetch ys (f i) = oi_fetch xs i
Proof
  Cases_on `oi_fetch ys (f i)` >> Cases_on `oi_fetch xs i` >>
  simp[LET_THM,cfo_seed_def,cfo_state_def,cfo_event_def,cfl_exec_def,cfl_map_def,
       cfl_map_ref_def,cfl_step_def,cfl_lookup_def,cfl_bind_def] >> metis_tac[]
QED

Theorem cfo_embeds_fetch:
  fcp_embeds f xs ys ⇔ ∀i. i < LENGTH xs ⇒ oi_fetch ys (f i) = oi_fetch xs i
Proof
  simp[fcp_embeds_def] >> metis_tac[oi_fetch_defined]
QED

(* This converse quantifies over the observer's action and refusal types.
   Relative clocks, reads and worker decisions are held fixed on both sides. *)
Theorem cfo_full_iff:
  fcp_embeds f xs ys ⇔
  ∀(t:'a cf_tree) rd (act:'s -> 's -> 'a -> 'e + 's) st.
    cfl_scoped (LENGTH xs) t ⇒
    cfl_exec rd act ys (cfl_map f t) (cfo_state f st) =
      cfo_result f (cfl_exec rd act xs t st)
Proof
  eq_tac >- metis_tac[cfo_exec] >>
  strip_tac >> simp[cfo_embeds_fetch] >> rpt strip_tac >>
  first_x_assum (qspecl_then
    [`CFNext (CFCap i) (ARB:'a) CFStop`,`ARB`,
     `λ(live:'s) origin (op:'a). INR live : 'e + 's`,`cfo_seed (ARB:'s)`] mp_tac) >>
  simp[SIMP_RULE (srw_ss()) [LET_THM] cfo_probe_exact]
QED

Triviality cfo_formed:
  fc_eval env term (FCCode t) ⇒
  (fce_observes env term rd act pool st out ⇔ cfl_exec rd act pool t st = out)
Proof
  simp[fce_observes_def] >> metis_tac[fc_eval_deterministic,fc_value_11]
QED

Triviality cfo_lit:
  fce_observes env (FCScript t) rd act pool st out ⇔ cfl_exec rd act pool t st = out
Proof metis_tac[cfo_formed,fc_eval_rules]
QED

(* Compare all runs of actual first-class source terms. Taking the image
   of their results is essential when several old addresses share a slot. *)
Theorem cfo_source_observers_iff:
  fcp_embeds f xs ys ⇔
    ∀env (term:'a fc_term) t rd (act:'s -> 's -> 'a -> 'e + 's) st out.
      fc_eval env term (FCCode t) ∧ cfl_scoped (LENGTH xs) t ⇒
      (fce_observes (fcp_env f env) (fcp_term f term) rd act ys (cfo_state f st) out ⇔
       ∃old. fce_observes env term rd act xs st old ∧ out = cfo_result f old)
Proof
  eq_tac >-
    (rpt strip_tac >>
     `fc_eval (fcp_env f env) (fcp_term f term) (FCCode (cfl_map f t))`
       by metis_tac[fcp_eval,fcp_mapval_def] >>
     metis_tac[cfo_formed,cfo_exec]) >>
  strip_tac >> simp[cfo_full_iff] >> rpt strip_tac >>
  first_x_assum (qspecl_then
    [`[]`,`FCScript t`,`t`,`rd`,`act`,`st`,`cfo_result f (cfl_exec rd act xs t st)`] mp_tac) >>
  simp[fcp_term_def,cfo_lit,el 4 (CONJUNCTS fc_eval_rules)]
QED

Theorem cfo_merge_pair:
  fcp_embeds (K 0) [a;b] [c] ⇔ a = c ∧ b = c
Proof
  `oi_fetch [a;b] 1 = SOME b` by EVAL_TAC >>
  simp[cfo_embeds_fetch,oi_fetch_def,DECIDE “∀i. i < 2 ⇔ i = 0 ∨ i = 1”] >>
  metis_tac[oi_fetch_def,SOME_11]
QED

(* A bounded request can exhaust formation, return a first-class value
   (including a closure with its environment), or yield a script to run. *)
Definition cfo_observe_value_def:
  cfo_observe_value rd act pool st v =
    case v of FCCode t => INR (cfl_exec rd act pool t st) | _ => INL v
End

Definition cfo_transfer_def:
  cfo_transfer f (INL v) = INL (fcp_mapval f v) /\
  cfo_transfer f (INR result) = INR (cfo_result f result)
End

Definition cfo_bounded_def:
  cfo_bounded k env term rd act pool st =
    OPTION_MAP (cfo_observe_value rd act pool st) (fc_run k env term)
End

Theorem cfo_bounded_transport:
  fcp_embeds f xs ys /\
  (∀code. fc_run k env term = SOME (FCCode code) ⇒ cfl_scoped (LENGTH xs) code) ⇒
  cfo_bounded k (fcp_env f env) (fcp_term f term) rd act ys (cfo_state f st) =
  OPTION_MAP (cfo_transfer f) (cfo_bounded k env term rd act xs st)
Proof
  simp[cfo_bounded_def,fcp_run_equivariant] >>
  Cases_on `fc_run k env term` >> simp[] >> Cases_on `x` >>
  simp[cfo_observe_value_def,cfo_transfer_def,fcp_mapval_def] >> metis_tac[cfo_exec]
QED

Theorem cfo_bounded_iff:
  fcp_embeds f xs ys ⇔
    ∀k env (term:'a fc_term) rd (act:'s -> 's -> 'a -> 'e + 's) st.
      (∀code. fc_run k env term = SOME (FCCode code) ⇒ cfl_scoped (LENGTH xs) code) ⇒
      cfo_bounded k (fcp_env f env) (fcp_term f term) rd act ys (cfo_state f st) =
      OPTION_MAP (cfo_transfer f) (cfo_bounded k env term rd act xs st)
Proof
  eq_tac >- metis_tac[cfo_bounded_transport] >>
  strip_tac >> simp[cfo_full_iff] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`SUC 0`,`[]`,`FCScript t`,`rd`,`act`,`st`] mp_tac) >>
  simp[cfo_bounded_def,fc_run_def,fcp_term_def,cfo_observe_value_def,cfo_transfer_def]
QED
