Theory runCallback
Ancestors
  openImage openClockObservation dependentFrameHandoff dependentFrame
  dependentFrameBranch dependentFrameStatus dependentFrameWarrant dependentFrameDemand
  requestGrowthCover requestGrowthSeam requestSchedule residentCalculus list alist option pair

(* The publication names the historical read/write observation. A write grant
   belongs to that op27 observation. The recipient checks its own op29 warrants
   independently on issue and return. *)
Datatype:
  rcb_terminal = RCBValue num | RCBWrite num num
End

Definition rcb_observe_def:
  rcb_observe out = case out of
      OIValue pc v => SOME (RCBValue v)
    | OIWrote pc g v => SOME (RCBWrite g v)
    | _ => NONE
End

Definition rcb_value_def:
  rcb_value (RCBValue v) = v /\ rcb_value (RCBWrite g v) = v
End

(* facts and tape are the donor's logical view after chart interpretation.
   The ordered tape includes every observation, including repeated queries. *)
Definition rcb_replay_def:
  rcb_replay code entry tape facts grants event (arms : (num # rc_term) list) =
    let replay = oi_run code code entry tape facts grants 0 in
    if SND replay = tape /\ rcb_observe (FST replay) = SOME event /\
       ALL_DISTINCT (MAP FST arms)
    then OPTION_MAP (λbody. (oco_word tape,body)) (ALOOKUP arms (rcb_value event))
    else NONE
End

Theorem rcb_replay_exact:
  rcb_replay code entry tape facts grants ev arms = SOME (word,body) <=>
    (?out. oi_run code code entry tape facts grants 0 = (out,tape) /\
           rcb_observe out = SOME ev) /\ ALL_DISTINCT (MAP FST arms) /\
    ALOOKUP arms (rcb_value ev) = SOME body /\ word = oco_word tape
Proof
  Cases_on `oi_run code code entry tape facts grants 0` >>
  Cases_on `ALOOKUP arms (rcb_value ev)` >>
  simp[rcb_replay_def,LET_THM] >> rw[] >> gvs[] >> metis_tac[]
QED

(* A history may differ in queried keys, intermediate answers, or historical
   grant. A shared arm table sees the selected syntax and the full clock. *)
Theorem rcb_replay_agreement:
  rcb_replay p e t fs gs a arms = SOME (w,x) /\
  rcb_replay q f u hs js b arms = SOME (v,y) ==>
  ((w,x) = (v,y) <=>
   oi_clock t = oi_clock u /\
   ALOOKUP arms (rcb_value a) = ALOOKUP arms (rcb_value b))
Proof
  simp[rcb_replay_exact,oco_clock_exact] >> metis_tac[]
QED

Theorem rcb_injective_arms:
  (!i j term. ALOOKUP arms i = SOME term /\ ALOOKUP arms j = SOME term ==> i = j) /\
  rcb_replay p e t fs gs a arms = SOME (w,x) /\
  rcb_replay q f u hs js b arms = SOME (v,y) ==>
  ((w,x) = (v,y) <=> oi_clock t = oi_clock u /\ rcb_value a = rcb_value b)
Proof
  rw[rcb_replay_exact,oco_clock_exact] >> eq_tac >> strip_tac >> gvs[] >>
  metis_tac[SOME_11]
QED

(* The installation on an exchange-scheduled receiver keeps each previously
   observed event in its own block. Only unobserved blocks can be rescheduled. *)
Theorem rcb_observed_schedule:
  !w. FLAT (MAP (λb. rq_schedule [b]) w) = w
Proof
  `!b. rq_schedule [b] = [b]` by (Cases >> simp[rq_schedule_def]) >>
  pop_assum (fn th => pure_rewrite_tac [th]) >> Induct >> simp[]
QED

Theorem rcb_seam_exact:
  rcb_replay code entry tape facts grants ev arms = SOME (word,body) ==>
  (rg_seam_ok live vs key B (route,t) (word,body) <=>
   route = oco_word tape /\ rg_body_ok live vs key B t /\
   rg_body_ok live vs key B body /\ !env. rc_eval env t = rc_eval env body)
Proof simp[rcb_replay_exact,rg_seam_observation] >> metis_tac[]
QED

(* The successful op27 replay supplies exactly one open case. The authored
   arm has to satisfy the key, shape, seam and warrant premises of op29 before
   an offer can be issued. The actual reply and current facts may subsequently
   differ from every input to the original run. *)
Theorem rcb_fresh_handoff:
  rcb_replay code entry history facts grants ev arms = SOME row /\ ALOOKUP ds i = SOME row /\
  df_run 2 n tape 2 i old fresh ds ss fs vs s pre post l r w a B = 7::offer ==>
  ?body.
    ALOOKUP arms (rcb_value ev) = SOME body /\ row = (oco_word history,body) /\
    offer = df_offer vs s pre post l w (oco_word history,body) /\
    !live actual.
      let miss = df_missing live
        (df_required 3 2 i old fresh ds ss vs s pre post l r w actual B) in
      df_run 3 n (tape ++ offer) 2 i old fresh ds
        ss live vs s pre post l r w actual B =
          if NULL miss then df_value vs s pre post l w actual (oco_word history,body)
          else df_facts_report miss
Proof
  Cases_on `row` >> strip_tac >>
  fs[rcb_replay_exact] >> gvs[] >>
  drule df_issue_return >> simp[df_lookup_def,LET_THM]
QED


(* One admitted question, one terminal, and two distinct replies. Each
   history selects its own open term even when the clock is identical. *)
Theorem rcb_one_read_selects:
  x <> y ==>
  let code = [OIAsk 0 [] 1; OIStop 0 1 0]; arms = [(x,RVar 0);(y,RLit 0)] in
  rcb_replay code 0 [(0,x,b)] [(0,x,b)] [] (RCBValue x) arms = SOME ([b],RVar 0) /\
  rcb_replay code 0 [(0,y,b)] [(0,y,b)] [] (RCBValue y) arms = SOME ([b],RLit 0)
Proof
  strip_tac >>
  `oi_fetch [OIAsk 0 [] 1; OIStop 0 1 0] 1 = SOME (OIStop 0 1 0)` by EVAL_TAC >>
  simp[rcb_replay_def,oi_run_def,oi_image_ok_def,oi_node_ok_def,
    oi_load_def,oi_advance_def,oi_next_def,oi_drive_def,oi_step_def,oi_fetch_def,
    oi_eval_def,oi_last_def,rcb_observe_def,rcb_value_def,oco_word_def,LET_THM]
QED
