Theory openImageExecution
Ancestors
  openImage frontierReplay frontierCheckpoint alist list sum option arithmetic pair

(* A bounded read may end early precisely where the next request has no
   answer or the program has finished. The tape retains complete replies. *)
Theorem oix_walk_budget:
  !fuel s tape u. af_walk step db fuel s = (tape,u) ==>
    LENGTH tape <= fuel /\
    (LENGTH tape = fuel \/ af_transition step db u = NONE)
Proof
  Induct >- simp[af_walk_def] >>
  rpt gen_tac >> Cases_on `af_transition step db s`
  >- (simp[af_walk_def] >> strip_tac >> gvs[]) >>
  PairCases_on `x` >> Cases_on `af_walk step db fuel x2` >>
  simp[af_walk_def] >> strip_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Theorem oix_stalled:
  af_transition step db s = NONE ==> af_walk step db n s = ([],s)
Proof
  Cases_on `n` >> simp[af_walk_def]
QED

Theorem oix_walk_exact:
  af_walk step db fuel s = (tape,u) <=>
    af_run step db s tape u /\ LENGTH tape <= fuel /\
    (LENGTH tape = fuel \/ af_transition step db u = NONE)
Proof
  eq_tac >- metis_tac[oix_walk_budget,af_walk_sound] >>
  strip_tac
  >- gvs[af_walk_exact] >>
  `?more. fuel = LENGTH tape + more` by metis_tac[LESS_EQUAL_ADD] >>
  `af_walk step db (LENGTH tape) s = (tape,u)` by metis_tac[af_walk_exact] >>
  `af_walk step db more u = ([],u)` by metis_tac[oix_stalled] >>
  qpat_x_assum `fuel = _` SUBST1_TAC >>
  once_rewrite_tac[af_walk_add] >> simp[]
QED

(* Questions and continuations are the observable instruction structure.
   Terminal values and write authority are read only at the reached node.
   The evidence supplied to a request includes both the answer and clock bit. *)
Definition oix_machine_def:
  oix_machine code pc =
    case oi_fetch code pc of
      SOME (OIAsk key cases fallback) =>
        INR (key,λ(a,b:bool). oi_next cases fallback a)
    | _ => INL ()
End

Definition oix_observe_def:
  oix_observe code facts grants pc tape =
    case oi_step code facts grants pc tape of
      OIAt out => out
    | OIMove u q a b => OIYield pc
End

Theorem oix_next:
  af_next (oix_machine code) pc q (a,b) = oi_advance code pc q a
Proof
  simp[oix_machine_def,af_next_def,oi_advance_def] >>
  Cases_on `oi_fetch code pc` >> simp[] >> Cases_on `x` >> simp[]
QED

Theorem oix_control:
  !t pc. af_control (oix_machine code) pc t = oi_pc code pc t
Proof
  Induct >- simp[af_control_def,oi_pc_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[af_control_def,oi_pc_def,oix_next] >>
  Cases_on `oi_advance code pc h0 h1` >> simp[]
QED

Theorem oix_transition:
  af_transition (oix_machine code) (ALOOKUP facts) pc =
    case oi_step code facts grants pc tape of OIAt out => NONE
    | OIMove u q a b => SOME ((q,a,b),u)
Proof
  simp[oix_machine_def,af_transition_def,oi_step_def] >>
  Cases_on `oi_fetch code pc` >> simp[] >> Cases_on `x` >> simp[] >>
  BasicProvers.every_case_tac >> simp[]
QED

(* The native loop is the ordinary adaptive walk followed by an observation
   at the actual final control. The archived prefix participates in the
   final value, and only newly consumed evidence counts against fuel. *)
Triviality oix_append_one:
  !hist x t. (hist ++ [x]) ++ t = hist ++ (x::t)
Proof
  Induct >> simp[]
QED

Theorem oix_drive:
  !fuel pc hist.
    oi_drive code facts grants fuel pc hist =
    let (extra,u) = af_walk (oix_machine code) (ALOOKUP facts) fuel pc in
      (oix_observe code facts grants u (hist ++ extra),hist ++ extra)
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `oi_step code facts grants pc hist` >>
      simp[oi_drive_def,af_walk_def,oix_observe_def]) >>
  rpt gen_tac >>
  qspecl_then [`code`,`facts`,`pc`,`grants`,`hist`] assume_tac
    (Q.GENL [`code`,`facts`,`pc`,`grants`,`tape`] oix_transition) >>
  Cases_on `oi_step code facts grants pc hist` >> gvs[af_walk_def,oi_drive_def,oix_observe_def] >>
  rename1 `oi_step code facts grants pc hist = OIMove u q a b` >>
  Cases_on `af_walk (oix_machine code) (ALOOKUP facts) fuel u` >>
  fs[oix_append_one]
QED

Triviality oix_observe_exact:
  oi_drive code facts grants fuel pc hist = (out,tape) <=>
  ?extra u. af_walk (oix_machine code) (ALOOKUP facts) fuel pc = (extra,u) /\
    tape = hist ++ extra /\ out = oix_observe code facts grants u tape
Proof
  simp[Once oix_drive] >> Cases_on `af_walk (oix_machine code) (ALOOKUP facts) fuel pc` >>
  simp[] >> metis_tac[]
QED

Theorem oix_exact_reach:
  oi_drive code facts grants fuel pc hist = (out,tape) <=>
  ?extra u.
    tape = hist ++ extra /\ oi_pc code pc extra = SOME u /\
    af_valid (ALOOKUP facts) extra /\ LENGTH extra <= fuel /\
    (LENGTH extra = fuel \/ af_transition (oix_machine code) (ALOOKUP facts) u = NONE) /\
    out = oix_observe code facts grants u tape
Proof
  simp[oix_observe_exact,oix_walk_exact,af_run_def,oix_control] >> metis_tac[]
QED

Theorem oix_splice:
  af_walk (oix_machine code) (ALOOKUP facts) n pc = (front,u) ==>
  oi_drive code facts grants (n+m) pc hist =
    oi_drive code facts grants m u (hist ++ front)
Proof
  strip_tac >>
  qsuff_tac `af_walk (oix_machine code) (ALOOKUP facts) (n+m) pc =
    let (back,v) = af_walk (oix_machine code) (ALOOKUP facts) m u in
      (front ++ back,v)`
  >- (strip_tac >> Cases_on `af_walk (oix_machine code) (ALOOKUP facts) m u` >>
      fs[] >> simp[oix_drive,APPEND_ASSOC]) >>
  once_rewrite_tac[af_walk_add] >> simp[]
QED

Theorem oix_observe_node:
  oix_observe code facts grants pc tape =
    case oi_fetch code pc of
      NONE => OIBad
    | SOME (OIStop b g c) => OIValue pc (oi_eval b g c tape)
    | SOME (OIAsk q cases fallback) =>
        if IS_SOME (ALOOKUP facts q) then OIYield pc else OIParked pc q
    | SOME (OIPut key b g c) =>
        if MEM key grants then OIWrote pc key (oi_eval b g c tape) else OIDenied pc key
Proof
  simp[oix_observe_def,oi_step_def] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> BasicProvers.every_case_tac >> gvs[]
QED

Triviality oix_yield_loc:
  OIYield u = oix_observe code facts grants pc tape ==> pc = u
Proof
  simp[oix_observe_node] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> rw[]
QED

Theorem oix_more_fuel:
  oi_drive code facts grants n pc hist = (OIYield u,kept) ==>
    oi_drive code facts grants (n+m) pc hist = oi_drive code facts grants m u kept
Proof
  Cases_on `af_walk (oix_machine code) (ALOOKUP facts) n pc` >>
  simp[Once oix_drive] >> strip_tac >>
  `u = r` by metis_tac[oix_yield_loc] >> gvs[] >> once_rewrite_tac[ADD_COMM] >> irule oix_splice >> simp[]
QED

Triviality oix_observed_write:
  OIWrote target key v = oix_observe code facts grants pc tape <=>
    target = pc /\ MEM key grants /\ ?b g c.
      oi_fetch code pc = SOME (OIPut key b g c) /\ v = oi_eval b g c tape
Proof
  simp[oix_observe_node] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> rw[] >> metis_tac[]
QED

Triviality oix_observed_denial:
  OIDenied target key = oix_observe code facts grants pc tape <=>
    target = pc /\ ~MEM key grants /\ ?b g c. oi_fetch code pc = SOME (OIPut key b g c)
Proof
  simp[oix_observe_node] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> rw[] >> metis_tac[]
QED

Triviality oix_put_stalls:
  oi_fetch code pc = SOME (OIPut key b g c) ==>
  af_transition (oix_machine code) (ALOOKUP facts) pc = NONE
Proof
  simp[oix_machine_def,af_transition_def]
QED

Theorem oix_write_exact:
  oi_drive code facts grants fuel pc hist = (OIWrote target key v,hist ++ extra) <=>
    oi_pc code pc extra = SOME target /\ af_valid (ALOOKUP facts) extra /\
    LENGTH extra <= fuel /\ MEM key grants /\ ?b g c.
      oi_fetch code target = SOME (OIPut key b g c) /\ v = oi_eval b g c (hist ++ extra)
Proof
  simp[oix_exact_reach,oix_observed_write] >> metis_tac[oix_put_stalls]
QED

Theorem oix_denied_exact:
  oi_drive code facts grants fuel pc hist = (OIDenied target key,hist ++ extra) <=>
    oi_pc code pc extra = SOME target /\ af_valid (ALOOKUP facts) extra /\
    LENGTH extra <= fuel /\ ~MEM key grants /\ ?b g c. oi_fetch code target = SOME (OIPut key b g c)
Proof
  simp[oix_exact_reach,oix_observed_denial] >> metis_tac[oix_put_stalls]
QED

(* Changing grants or an unobserved row never changes the old address path.
   Revoking the reached grant changes exactly the terminal decision. A changed
   clock bit invalidates an archived answer even when its numeric value agrees. *)
Theorem oix_regrant:
  oi_drive code facts grants fuel pc hist = (OIWrote target key v,hist ++ extra) ==>
    (oi_drive code newfacts newgrants fuel pc hist =
       ((if MEM key newgrants then OIWrote target key v else OIDenied target key),hist ++ extra)
     <=> af_valid (ALOOKUP newfacts) extra)
Proof
  simp[oix_write_exact] >> strip_tac >> Cases_on `MEM key newgrants` >>
  simp[oix_write_exact,oix_denied_exact] >> metis_tac[]
QED

Triviality oix_observed_park:
  OIParked target key = oix_observe code facts grants pc tape <=>
    target = pc /\ ALOOKUP facts key = NONE /\
    ?cases fallback. oi_fetch code pc = SOME (OIAsk key cases fallback)
Proof
  simp[oix_observe_node] >> Cases_on `oi_fetch code pc` >> simp[] >>
  Cases_on `x` >> simp[] >> BasicProvers.every_case_tac >> gvs[] >>
  Cases_on `key = n` >> gvs[] >> metis_tac[IS_SOME_DEF]
QED

Triviality oix_missing_stalls:
  oi_fetch code pc = SOME (OIAsk key cases fallback) /\ ALOOKUP facts key = NONE ==>
  af_transition (oix_machine code) (ALOOKUP facts) pc = NONE
Proof
  simp[oix_machine_def,af_transition_def]
QED

Theorem oix_parked_exact:
  oi_drive code facts grants fuel pc hist = (OIParked target key,hist ++ front) <=>
    oi_pc code pc front = SOME target /\ af_valid (ALOOKUP facts) front /\
    LENGTH front <= fuel /\ ALOOKUP facts key = NONE /\
    ?cases fallback. oi_fetch code target = SOME (OIAsk key cases fallback)
Proof
  simp[oix_exact_reach,oix_observed_park] >> metis_tac[oix_missing_stalls]
QED

(* A fresh answer can be obtained from another cut. Exactly reproducing the
   old prefix reenters its saved control, and the supplied answer selects the
   next state. Its clock bit is appended even when both branches share a PC. *)
Theorem oix_wake_at:
  oi_pc code pc front = SOME target /\ af_valid (ALOOKUP newfacts) front /\
  oi_fetch code target = SOME (OIAsk key cases fallback) /\
  ALOOKUP newfacts key = SOME (answer,bit) ==>
    oi_drive code newfacts newgrants (LENGTH front + SUC n) pc hist =
    oi_drive code newfacts newgrants n (oi_next cases fallback answer)
      ((hist ++ front) ++ [(key,answer,bit)])
Proof
  strip_tac >>
  `af_walk (oix_machine code) (ALOOKUP newfacts) (LENGTH front) pc = (front,target)`
    by simp[GSYM af_walk_exact,af_run_def,oix_control] >>
  `oi_drive code newfacts newgrants (LENGTH front + SUC n) pc hist =
   oi_drive code newfacts newgrants (SUC n) target (hist ++ front)` by metis_tac[oix_splice] >>
  simp[oi_drive_def,oi_step_def]
QED

Theorem oix_parked_fill:
  oi_drive code facts grants fuel pc hist = (OIParked target key,hist ++ front) ==>
  key NOTIN af_reads front /\ ?cases fallback.
    oi_fetch code target = SOME (OIAsk key cases fallback) /\
    !answer bit n now.
     oi_drive code ((key,answer,bit)::facts) now (LENGTH front + SUC n) pc hist =
     oi_drive code ((key,answer,bit)::facts) now n (oi_next cases fallback answer)
       ((hist ++ front) ++ [(key,answer,bit)])
Proof
  rewrite_tac[oix_parked_exact] >> strip_tac >>
  `key NOTIN af_reads front` by (fs[af_valid_mem,af_read_mem] >> metis_tac[NOT_SOME_NONE]) >>
  simp[] >> rpt gen_tac >> irule oix_wake_at >> simp[ALOOKUP_def] >>
  fs[af_valid_mem,af_read_mem] >> rpt strip_tac >> simp[ALOOKUP_def] >> metis_tac[]
QED
