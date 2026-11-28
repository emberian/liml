Theory dependentRepairWorker
Ancestors
  dependentFrame dependentFrameRepair dependentFrameDemand frontierNative frontierReplay rich_list list pair arithmetic option pred_set

(* Admission is checked before each handoff. A destination adds its local
   facts and chooses which cached statements it accepts from the source. *)
Definition drw_handoff_def:
  drw_handoff localFacts keep i fs =
    localFacts i ++ FILTER (keep i) fs
End

Definition drw_origin_def:
  drw_origin localFacts keep i [] = SOME [] /\
  drw_origin localFacts keep i (ds::rest) =
    case drw_origin localFacts keep (SUC i) rest of
      NONE => NONE
    | SOME later =>
      let carried = df_missing (localFacts i) later in
        if EVERY (keep i) carried then SOME (nub (ds ++ carried)) else NONE
End

Definition drw_route_def:
  (drw_route localFacts keep i fs [] <=> T) /\
  (drw_route localFacts keep i fs (ds::rest) <=>
    set ds SUBSET set fs /\
    drw_route localFacts keep (SUC i) (drw_handoff localFacts keep i fs) rest)
End

Theorem drw_crossing:
  set later SUBSET set (drw_handoff localFacts keep i fs) <=>
  EVERY (keep i) (df_missing (localFacts i) later) /\
  set (df_missing (localFacts i) later) SUBSET set fs
Proof
  simp[drw_handoff_def,SUBSET_DEF,MEM_FILTER,EVERY_MEM,df_missing_mem] >>
  metis_tac[]
QED

(* Backward transport computes both possibilities: a least origin inventory,
   or a later revocation that no choice of origin inventory can overcome. *)
Theorem drw_origin_exact:
  !demands i fs. drw_route localFacts keep i fs demands <=>
    ?required. drw_origin localFacts keep i demands = SOME required /\
               set required SUBSET set fs
Proof
  Induct >> simp[drw_route_def,drw_origin_def] >> rpt gen_tac >>
  Cases_on `drw_origin localFacts keep (SUC i) demands` >>
  simp[drw_crossing,LET_THM] >>
  Cases_on `EVERY (keep i) (df_missing (localFacts i) x)` >>
  simp[SUBSET_DEF,MEM_nub] >> metis_tac[]
QED

Theorem drw_origin_blocked_handoff:
  drw_origin localFacts keep (SUC i) tail = SOME later ==>
  (drw_origin localFacts keep i (ds::tail) = NONE <=>
   ?f. MEM f later /\ ~MEM f (localFacts i) /\ ~keep i f)
Proof simp[drw_origin_def,LET_THM,EVERY_MEM,df_missing_mem] >> metis_tac[]
QED

Theorem drw_origin_unrepairable:
  drw_origin localFacts keep i demands = NONE <=>
  !fs. ~drw_route localFacts keep i fs demands
Proof
  simp[drw_origin_exact] >>
  Cases_on `drw_origin localFacts keep i demands` >> simp[] >>
  metis_tac[SUBSET_REFL]
QED

Theorem drw_origin_donation:
  drw_origin localFacts keep i demands = SOME required ==>
  (drw_route localFacts keep i (offers ++ fs) demands <=>
   set (df_missing fs required) SUBSET set offers)
Proof simp[drw_origin_exact,GSYM df_missing_empty,df_missing_least]
QED

Definition drw_funded_def:
  (drw_funded localFacts keep i fs [] grants <=> (grants = [])) /\
  (drw_funded localFacts keep i fs (ds::rest) grants <=>
    case grants of [] => F | add::later =>
      set ds SUBSET set (add ++ fs) /\
      drw_funded localFacts keep (SUC i)
        (drw_handoff localFacts keep i (add ++ fs)) rest later)
End

(* Donations are physical occurrences. The same fact can be requested again
   after a cache is invalidated, or supplied at the next vat by its own cut. *)
Definition drw_refuel_def:
  drw_refuel localFacts keep i fs [] = [] /\
  drw_refuel localFacts keep i fs (ds::rest) =
    let extra = df_missing fs ds in
      extra :: drw_refuel localFacts keep (SUC i)
        (drw_handoff localFacts keep i (extra ++ fs)) rest
End

Theorem drw_refuel_funded:
  !demands i fs. drw_funded localFacts keep i fs demands
                         (drw_refuel localFacts keep i fs demands)
Proof
  Induct >> simp[drw_funded_def,drw_refuel_def,LET_THM] >>
  simp[SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

Theorem drw_due_now:
  drw_funded localFacts keep i fs (ds::rest) (offer::later) ==>
  set (df_missing fs ds) SUBSET set offer
Proof simp[drw_funded_def,GSYM df_missing_empty,df_missing_least]
QED

Theorem drw_due_again:
  MEM f (df_missing (drw_handoff localFacts keep i (offer ++ fs)) ds) <=>
  MEM f ds /\ ~MEM f (localFacts i) /\
  (~keep i f \/ (~MEM f offer /\ ~MEM f fs))
Proof simp[drw_handoff_def,df_missing_mem,MEM_FILTER] >> metis_tac[]
QED

(* A receiver re-enters each captured continuation with the word recomputed
   by its worker at that cut. A grant belongs to that particular invocation. *)
Definition drw_replay_def:
  drw_replay read step localFacts keep i fs s [] grants =
    (if grants = [] then SOME s else NONE) /\
  drw_replay read step localFacts keep i fs s ((q,a)::rest) grants =
    (case grants of [] => NONE | offer::later =>
      let now = offer ++ fs in
      let word = read now q in
      if word <> a then NONE else
        case af_next step s q a of NONE => NONE | SOME v =>
          drw_replay read step localFacts keep (SUC i)
                     (drw_handoff localFacts keep i now) v rest later)
End

(* One cut-exact criterion for each fixed recorded word extends to a whole
   adaptive history, including the identical residual continuation state. *)
Theorem drw_replay_exact:
  !t i fs s grants u.
   EVERY (λ(q,a). !now. (read now q = a <=> set (need q) SUBSET set now)) t ==>
   ((drw_replay read step localFacts keep i fs s t grants = SOME u) <=>
      af_control step s t = SOME u /\
      drw_funded localFacts keep i fs (MAP (need o FST) t) grants)
Proof
  Induct >- simp[drw_replay_def,af_control_def,drw_funded_def,CONJ_COMM] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[drw_replay_def,af_control_def,drw_funded_def,LET_THM] >>
  rpt strip_tac >> Cases_on `grants` >> simp[] >>
  Cases_on `af_next step s h0 h1` >> simp[] >> metis_tac[]
QED

Theorem drw_funded_empty:
  !demands i fs.
    drw_funded localFacts keep i fs demands (REPLICATE (LENGTH demands) []) <=>
    drw_route localFacts keep i fs demands
Proof Induct >> simp[drw_funded_def,drw_route_def,REPLICATE]
QED

(* The saved prefix and its partially normalized source belong to the call.
   The existing request record supplies its closure and clock. A whole
   family dispatch has mode 0; a selected dispatch uses the archived side. *)
Datatype:
  drw_call = DRWCall num num (num list) bool afn_question
End

Definition drw_native_def:
  drw_native fs (DRWCall ph k wds whole q) =
    df_run ph k wds (if whole then 0 else afn_mode q) q.case_number
      q.family.old_rows q.family.new_cases q.family.donor_rows q.family.overlaps
      fs q.locals q.start_port q.prefix_word q.suffix_word q.source_key q.target_key
      q.warrant_number q.reply_number q.result_type
End

Definition drw_need_def:
  drw_need (DRWCall ph k wds whole q) =
    df_required ph (if whole then 0 else afn_mode q) q.case_number
      q.family.old_rows q.family.new_cases q.family.donor_rows q.family.overlaps
      q.locals q.start_port q.prefix_word q.suffix_word q.source_key q.target_key
      q.warrant_number q.reply_number q.result_type
End

(* Each event may have been recorded at a different cut. Fixing the archived
   word commits to the chosen donor and the observable transport and reply. *)
Definition drw_attested_def:
  drw_attested (q,out) <=> df_live_result out /\ ?old. drw_native old q = out
End

Theorem drw_native_recheck:
  drw_attested (q,out) ==>
  (drw_native now q = out <=> set (drw_need q) SUBSET set now)
Proof
  Cases_on `q` >> simp[drw_attested_def,drw_native_def,drw_need_def] >>
  metis_tac[df_run_recheck_iff,df_missing_empty]
QED

Theorem drw_execute_history:
  EVERY drw_attested t ==>
  ((drw_replay drw_native step localFacts keep i fs s t grants = SOME u) <=>
   af_control step s t = SOME u /\
   drw_funded localFacts keep i fs (MAP (drw_need o FST) t) grants)
Proof
  strip_tac >> irule drw_replay_exact >>
  fs[EVERY_MEM,FORALL_PROD] >> metis_tac[drw_native_recheck]
QED

Triviality drw_option_ext:
  (!v. (x = SOME v) <=> (y = SOME v)) ==> x = y
Proof Cases_on `x` >> Cases_on `y` >> simp[] >> metis_tac[]
QED

Theorem drw_execute_just_in_time:
  EVERY drw_attested t ==>
  (drw_replay drw_native step localFacts keep i fs s t
      (drw_refuel localFacts keep i fs (MAP (drw_need o FST) t)) =
   af_control step s t)
Proof
  strip_tac >> irule drw_option_ext >> simp[drw_execute_history,drw_refuel_funded]
QED

Triviality drw_funded_map_empty:
  drw_funded localFacts keep i fs (MAP f xs) (REPLICATE (LENGTH xs) []) <=>
  drw_route localFacts keep i fs (MAP f xs)
Proof
  mp_tac (Q.SPECL [`MAP f xs`,`i`,`fs`] drw_funded_empty) >> simp[]
QED

(* Can an origin vat preload this entire run? NONE identifies an impossible
   handoff; SOME ds gives the least extra facts relative to its current cut. *)
Theorem drw_execute_from_origin:
  EVERY drw_attested t /\ af_control step s t = SOME u ==>
  ((drw_replay drw_native step localFacts keep i (offer ++ fs) s t
             (REPLICATE (LENGTH t) []) = SOME u) <=>
   ?ds. drw_origin localFacts keep i (MAP (drw_need o FST) t) = SOME ds /\
        set (df_missing fs ds) SUBSET set offer)
Proof
  strip_tac >> simp[drw_execute_history,drw_funded_map_empty,drw_origin_exact] >>
  Cases_on `drw_origin localFacts keep i (MAP (drw_need o FST) t)` >> simp[] >>
  simp[SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED
