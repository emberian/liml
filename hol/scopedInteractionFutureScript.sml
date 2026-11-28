Theory scopedInteractionFuture
Ancestors scopedInteractionGate scopedDebtCredit scopedReplyFamily scopedOperationProgram
          list option pair alist arithmetic

(* Each resident turn returns an observed effect and its actual residual.
   A refused control is representable by NONE; any state change on a
   refusal still contributes the reached view. *)
Definition sif_trace_def:
  sif_trace step view x [] = [] /\
  sif_trace step view x (c::cs) =
    let out = step x c; y = SND out in
      (FST out,view y) :: sif_trace step view y cs
End

Definition sif_future_def:
  sif_future left lv x right rv y <=>
    lv x = rv y /\ !word. sif_trace left lv x word = sif_trace right rv y word
End

Theorem sif_future_unfold:
  sif_future left lv x right rv y <=>
  lv x = rv y /\ !cmd.
    FST (left x cmd) = FST (right y cmd) /\
    sif_future left lv (SND (left x cmd)) right rv (SND (right y cmd))
Proof
  simp_tac bool_ss [sif_future_def] >> eq_tac >> strip_tac >> simp[] 
  >- (gen_tac >> first_assum (qspec_then `[cmd]` mp_tac) >>
      simp_tac (srw_ss()) [sif_trace_def,LET_THM] >> strip_tac >> simp[] >> gen_tac >>
      first_assum (qspec_then `cmd::word` mp_tac) >> simp_tac (srw_ss()) [sif_trace_def,LET_THM] >>
      metis_tac[])
  >> Cases >> simp[sif_trace_def,LET_THM] >> metis_tac[]
QED

Definition sif_closed_def:
  sif_closed rel left lv right rv <=>
    !x y. rel x y ==>
      lv x = rv y /\ !cmd. FST (left x cmd) = FST (right y cmd) /\
        rel (SND (left x cmd)) (SND (right y cmd))
End

Triviality sif_closed_traces:
  !word x y. sif_closed rel left lv right rv /\ rel x y ==>
     sif_trace left lv x word = sif_trace right rv y word
Proof
  Induct >> simp[sif_trace_def,LET_THM] >> metis_tac[sif_closed_def]
QED

Theorem sif_future_exact:
  sif_future left lv x right rv y <=>
  ?rel. rel x y /\ sif_closed rel left lv right rv
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `\a b. sif_future left lv a right rv b` >>
      simp[sif_closed_def] >> metis_tac[sif_future_unfold])
  >> metis_tac[sif_closed_def,sif_closed_traces,sif_future_def]
QED

(* A state summary on a closed live domain is sufficient for the whole
   future exactly when it determines the current effect *and* next summary
   for every command. This condition includes refusals. *)
Theorem sif_summary_exact:
  (!x c. live x ==> live (SND (step x c))) ==>
  ((!x y. live x /\ live y /\ view x = view y ==>
          sif_future step view x step view y) <=>
   (!x y c. live x /\ live y /\ view x = view y ==>
      FST (step x c) = FST (step y c) /\
      view (SND (step x c)) = view (SND (step y c))))
Proof
  strip_tac >> eq_tac
  >- metis_tac[sif_future_unfold,sif_future_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  rewrite_tac[sif_future_exact] >>
  qexists_tac `\u v. live u /\ live v /\ view u = view v` >>
  simp[sif_closed_def] >> metis_tac[]
QED

(* The next input may depend on every earlier observation. Fuel bounds
   the experimental transcript, not the resident or the command alphabet. *)
Definition sif_dialogue_def:
  sif_dialogue 0 decide step view x past = [] /\
  sif_dialogue (SUC fuel) decide step view x past =
    case decide (view x) past of NONE => [] | SOME cmd =>
      let result = step x cmd; y = SND result;
          event = (cmd,FST result,view y)
      in event :: sif_dialogue fuel decide step view y (past ++ [event])
End

Theorem sif_future_dialogue:
  !fuel x y past. sif_future left lv x right rv y ==>
    sif_dialogue fuel decide left lv x past = sif_dialogue fuel decide right rv y past
Proof
  Induct >> simp[sif_dialogue_def,LET_THM] >> rpt gen_tac >> strip_tac >>
  drule (iffLR sif_future_unfold) >> strip_tac >>
  Cases_on `decide (rv y) past` >> simp[] >>
  first_x_assum (qspec_then `x'` strip_assume_tac) >> simp[] >>
  metis_tac[sif_future_def]
QED

(* A funded return may still be parked on the owner. Its control surface
   offers no debts until the next family is checked against the raw cut. *)
Definition sif_parked_def:
  sif_parked (SFPaid slots) = SFWait slots [] /\
  sif_parked (SFWait slots debts) = SFWait slots debts /\
  sif_parked SFUnavailable = SFUnavailable
End

Theorem sif_credit_history_exposed:
  sf_extends old new /\ sf_gate [g] old q row j = SFPaid paid /\
  sf_gate [] new q row j = SFWait slots [g] /\ sf_gate [g] new q row j = SFPaid slots /\
  ALOOKUP slots id = SOME g ==>
  let controls raw credit = sig_select old (sif_parked (sde_report raw credit old NONE q row j)) [(name,new)];
      reached raw credit = sig_select new (sif_parked (sde_report raw credit old (SOME new) q row j)) []
  in
    (!c. controls [] [g] c = controls [g] [] c) /\
    controls [] [g] (SIGAdopt name) = SOME (SIGGrow name new) /\
    reached [] [g] (SIGRequest id) = SOME (SIGAsk id g) /\
    reached [g] [] (SIGRequest id) = NONE
Proof simp[sde_report_def,sif_parked_def,sig_select_def,LET_THM,ALOOKUP_def]
QED

(* These premises occur at the actual return with argument and reply 7.
   The added label 11 asks for the same ground as the old label 10. *)
Theorem sif_credit_experiment_exists:
  let g = (8n,4n,7n); q = [0n;0;0;0;0;0;7]; row = q ++ [7]
  in ?old new paid slots.
     sf_extends old new /\ sf_gate [g] old q row [] = SFPaid paid /\
     sf_gate [] new q row [] = SFWait slots [g] /\
     sf_gate [g] new q row [] = SFPaid slots /\ ALOOKUP slots 10 = SOME g
Proof
  simp_tac bool_ss [LET_THM] >>
  mp_tac sde_same_ground_new_label >>
  simp_tac (srw_ss()) [LET_THM,sde_report_def] >> metis_tac[ALOOKUP_def]
QED
