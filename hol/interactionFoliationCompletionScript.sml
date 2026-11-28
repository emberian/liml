Theory interactionFoliationCompletion
Ancestors interactionFoliationProjection interactionFoliationProbe relation sum pred_set pair

(* Positive readback cells identify clocks. Negative cells forbid an
   identification. Grade values in the canonical realizations below are
   names, so numeric names already admit numeric grades. *)
Definition ifk_fits_def:
  ifk_fits pos neg grade <=>
    (!x y. pos x y ==> grade x = grade y) /\
    (!x y. neg x y ==> grade x <> grade y)
End

Definition ifk_consistent_def:
  ifk_consistent pos neg <=> !x y. neg x y ==> ~EQC pos x y
End

Definition ifk_blocked_def:
  ifk_blocked pos neg a b <=>
    ?x y. neg x y /\
      ((EQC pos a x /\ EQC pos b y) \/ (EQC pos a y /\ EQC pos b x))
End

Definition ifk_grade_def:
  ifk_grade pos x = @z. EQC pos x z
End

Triviality ifk_grade_member:
  EQC pos x (ifk_grade pos x)
Proof simp[ifk_grade_def] >> SELECT_ELIM_TAC >> metis_tac[EQC_REFL]
QED

Theorem ifk_grade_eq:
  ifk_grade pos x = ifk_grade pos y <=> EQC pos x y
Proof
  eq_tac >- metis_tac[ifk_grade_member,EQC_SYM,EQC_TRANS] >>
  strip_tac >>
  `EQC pos x = EQC pos y` by
    (simp[FUN_EQ_THM] >> metis_tac[EQC_SYM,EQC_TRANS]) >>
  simp[ifk_grade_def]
QED

Triviality ifk_fits_closure:
  ifk_fits pos neg g ==> !x y. EQC pos x y ==> g x = g y
Proof
  strip_tac >> ho_match_mp_tac EQC_INDUCTION >> fs[ifk_fits_def] >>
  metis_tac[]
QED

Theorem ifk_canonical_fits:
  ifk_fits pos neg (ifk_grade pos) <=> ifk_consistent pos neg
Proof simp[ifk_fits_def,ifk_consistent_def,ifk_grade_eq,EQC_R]
QED

Theorem ifk_any_consistent:
  ifk_fits pos neg grade ==> ifk_consistent pos neg
Proof
  strip_tac >> drule ifk_fits_closure >>
  fs[ifk_consistent_def,ifk_fits_def] >> metis_tac[]
QED

Theorem ifk_has_completion:
  (?g:'a -> 'a. ifk_fits pos neg g) <=> ifk_consistent pos neg
Proof metis_tac[ifk_canonical_fits,ifk_any_consistent]
QED

(* Identify the two indicated classes and no other formerly distinct pair. *)
Definition ifk_join_grade_def:
  ifk_join_grade pos a b x =
    if EQC pos b x then ifk_grade pos a else ifk_grade pos x
End

Theorem ifk_join_grade_eq:
  ifk_join_grade pos a b x = ifk_join_grade pos a b y <=>
  EQC pos x y \/ (EQC pos a x /\ EQC pos b y) \/
                (EQC pos a y /\ EQC pos b x)
Proof
  rw[ifk_join_grade_def,ifk_grade_eq] >>
  metis_tac[EQC_SYM,EQC_TRANS]
QED

Theorem ifk_join_grade_fits:
  ifk_fits pos neg (ifk_join_grade pos a b) <=>
  ifk_consistent pos neg /\ ~ifk_blocked pos neg a b
Proof
  simp[ifk_fits_def,ifk_join_grade_eq,ifk_consistent_def,ifk_blocked_def] >>
  metis_tac[EQC_R]
QED

Triviality ifk_blocked_apart:
  ifk_fits pos neg g /\ ifk_blocked pos neg a b ==> g a <> g b
Proof
  rw[ifk_blocked_def] >> drule ifk_fits_closure >>
  fs[ifk_fits_def] >> metis_tac[]
QED

Theorem ifk_may_separate:
  (?g:'a -> 'a. ifk_fits pos neg g /\ g a <> g b) <=>
  ifk_consistent pos neg /\ ~EQC pos a b
Proof metis_tac[ifk_any_consistent,ifk_fits_closure,ifk_canonical_fits,ifk_grade_eq]
QED

Theorem ifk_may_identify:
  (?g:'a -> 'a. ifk_fits pos neg g /\ g a = g b) <=>
  ifk_consistent pos neg /\ ~ifk_blocked pos neg a b
Proof
  eq_tac >- metis_tac[ifk_any_consistent,ifk_blocked_apart] >>
  strip_tac >> qexists_tac `ifk_join_grade pos a b` >>
  simp[ifk_join_grade_fits,ifk_join_grade_eq]
QED

(* Complete the unknown initial state by arming every hidden name. Each
   previously disarmed name gets a private grade. A visible disarmed name
   still has a dark initial bit; a hidden disarmed probe can fire its new
   private grade without extinguishing any visible offer. *)
Definition ifk_live_def:
  ifk_live visible armed a <=> ~visible a \/ armed a
End

Definition ifk_promote_def:
  ifk_promote grade live a = if live a then INL (grade a) else INR a
End

Theorem ifk_promote_capture:
  ifq_capture inputs visible (ifk_promote grade live) (ifk_live visible live) =
  ifq_capture inputs visible grade live
Proof
  simp[ifq_capture_def,ifp_footprint_def,ifk_live_def,FUN_EQ_THM] >>
  rw[ifk_promote_def] >> metis_tac[]
QED

Definition ifk_eligible_def:
  ifk_eligible inputs visible armed a v <=>
    inputs a /\ ifk_live visible armed a /\ visible v /\ armed v
End

Theorem ifk_canonical_cell:
  SND (ifq_capture inputs visible g (ifk_live visible armed)) a v <=>
  ifk_eligible inputs visible armed a v /\ g a = g v
Proof
  simp[ifq_capture_def,ifp_footprint_def,ifk_eligible_def,ifk_live_def] >>
  metis_tac[]
QED

Theorem ifk_promoted_cell:
  (!v. visible v ==> (live v <=> armed v)) ==>
  (SND (ifq_capture inputs visible g live) a v <=>
   ifk_eligible inputs visible armed a v /\
   ifk_promote g live a = ifk_promote g live v)
Proof
  strip_tac >>
  `ifk_live visible armed = ifk_live visible live` by
    (rw[FUN_EQ_THM,ifk_live_def] >> metis_tac[]) >>
  metis_tac[ifk_canonical_cell,ifk_promote_capture]
QED

(* Each positive cell records a closed visible offer after one input. A
   negative cell records an open offer or a dark display. The initial bits
   were read separately. Only negatives on eligible endpoints constrain the
   grade assignment. *)
Definition ifk_screen_def:
  ifk_screen inputs visible armed pos neg g live <=>
    (!v. visible v ==> (live v <=> armed v)) /\
    (!a v. pos a v ==> SND (ifq_capture inputs visible g live) a v) /\
    (!a v. neg a v ==> ~SND (ifq_capture inputs visible g live) a v)
End

Definition ifk_valid_def:
  ifk_valid inputs visible armed pos <=>
    !a v. pos a v ==> ifk_eligible inputs visible armed a v
End

Definition ifk_active_neg_def:
  ifk_active_neg inputs visible armed neg a v <=>
    neg a v /\ ifk_eligible inputs visible armed a v
End

Theorem ifk_promoted_fits:
  ifk_screen inputs visible armed pos neg g live ==>
  ifk_valid inputs visible armed pos /\
  ifk_fits pos (ifk_active_neg inputs visible armed neg) (ifk_promote g live)
Proof
  rw[ifk_screen_def,ifk_valid_def,ifk_fits_def,ifk_active_neg_def] >>
  metis_tac[ifk_promoted_cell]
QED

Theorem ifk_canonical_screen:
  ifk_screen inputs visible armed pos neg g (ifk_live visible armed) <=>
  ifk_valid inputs visible armed pos /\
  ifk_fits pos (ifk_active_neg inputs visible armed neg) g
Proof
  simp[ifk_screen_def,ifk_canonical_cell,ifk_valid_def,
       ifk_fits_def,ifk_active_neg_def,ifk_live_def] >>
  metis_tac[]
QED

Theorem ifk_screen_exists:
  (?g:'a -> 'a. ?live. ifk_screen inputs visible armed pos neg g live) <=>
  ifk_valid inputs visible armed pos /\
  ifk_consistent pos (ifk_active_neg inputs visible armed neg)
Proof
  eq_tac >- metis_tac[ifk_promoted_fits,ifk_any_consistent] >>
  metis_tac[ifk_canonical_screen,ifk_canonical_fits]
QED

Definition ifk_answer_def:
  ifk_answer inputs visible armed pos neg a v bit <=>
    ?g:'a -> 'a. ?live.
      ifk_screen inputs visible armed pos neg g live /\
      (SND (ifq_capture inputs visible g live) a v <=> bit)
End

Theorem ifk_closed_answer:
  ifk_answer inputs visible armed pos neg a v T <=>
  ifk_valid inputs visible armed pos /\
  ifk_consistent pos (ifk_active_neg inputs visible armed neg) /\
  ifk_eligible inputs visible armed a v /\
  ~ifk_blocked pos (ifk_active_neg inputs visible armed neg) a v
Proof
  simp[ifk_answer_def] >> eq_tac
  >- (strip_tac >> drule ifk_promoted_fits >> strip_tac >>
      `SND (ifq_capture inputs visible g live) a v <=>
       ifk_eligible inputs visible armed a v /\
       ifk_promote g live a = ifk_promote g live v` by
        (irule ifk_promoted_cell >> fs[ifk_screen_def]) >>
      imp_res_tac ifk_any_consistent >> metis_tac[ifk_blocked_apart]) >>
  strip_tac >>
  qexistsl_tac [`ifk_join_grade pos a v`, `ifk_live visible armed`] >>
  simp[ifk_canonical_screen,ifk_join_grade_fits,ifk_canonical_cell,ifk_join_grade_eq]
QED

Theorem ifk_open_answer:
  ifk_answer inputs visible armed pos neg a v F <=>
  ifk_valid inputs visible armed pos /\
  ifk_consistent pos (ifk_active_neg inputs visible armed neg) /\
  (~ifk_eligible inputs visible armed a v \/ ~EQC pos a v)
Proof
  simp[ifk_answer_def] >> eq_tac
  >- (strip_tac >> drule ifk_promoted_fits >> strip_tac >>
      `SND (ifq_capture inputs visible g live) a v <=>
       ifk_eligible inputs visible armed a v /\
       ifk_promote g live a = ifk_promote g live v` by
        (irule ifk_promoted_cell >> fs[ifk_screen_def]) >>
      imp_res_tac ifk_any_consistent >> metis_tac[ifk_fits_closure]) >>
  strip_tac >> qexistsl_tac [`ifk_grade pos`, `ifk_live visible armed`] >>
  simp[ifk_canonical_screen,ifk_canonical_fits,ifk_canonical_cell,ifk_grade_eq]
QED

Theorem ifk_joint_evidence:
  ifk_screen inputs visible armed (λa v. p a v \/ q a v)
      (λa v. n a v \/ m a v) g live <=>
  ifk_screen inputs visible armed p n g live /\
  ifk_screen inputs visible armed q m g live
Proof simp[ifk_screen_def] >> metis_tac[]
QED

Definition ifk_questions_def:
  ifk_questions inputs visible armed pos neg =
    {(a,v) | ifk_answer inputs visible armed pos neg a v T /\
             ifk_answer inputs visible armed pos neg a v F}
End

Theorem ifk_question_cell:
  (a,v) IN ifk_questions inputs visible armed pos neg <=>
  ifk_valid inputs visible armed pos /\
  ifk_consistent pos (ifk_active_neg inputs visible armed neg) /\
  ifk_eligible inputs visible armed a v /\ ~EQC pos a v /\
  ~ifk_blocked pos (ifk_active_neg inputs visible armed neg) a v
Proof simp[ifk_questions_def,ifk_closed_answer,ifk_open_answer] >> metis_tac[]
QED

Definition ifk_record_def:
  ifk_record known bit a v x y <=>
    known x y \/ (bit /\ x = a /\ y = v)
End

Theorem ifk_refine_screen:
  ifk_screen inputs visible armed (ifk_record pos bit a v)
    (ifk_record neg (~bit) a v) g live <=>
  ifk_screen inputs visible armed pos neg g live /\
  (SND (ifq_capture inputs visible g live) a v <=> bit)
Proof simp[ifk_screen_def,ifk_record_def] >> metis_tac[]
QED

Theorem ifk_refine_possible:
  (?g:'a -> 'a. ?live.
    ifk_screen inputs visible armed (ifk_record pos bit a v)
      (ifk_record neg (~bit) a v) g live) <=>
  ifk_answer inputs visible armed pos neg a v bit
Proof simp[ifk_refine_screen,ifk_answer_def]
QED

Theorem ifk_refine_questions:
  ifk_questions inputs visible armed (ifk_record pos bit a v)
    (ifk_record neg (~bit) a v) SUBSET
  (ifk_questions inputs visible armed pos neg DELETE (a,v))
Proof
  simp[SUBSET_DEF,FORALL_PROD,ifk_questions_def,ifk_answer_def,ifk_refine_screen] >>
  metis_tac[]
QED

Theorem ifk_questions_finite:
  FINITE inputs /\ FINITE visible ==>
  FINITE (ifk_questions inputs visible armed pos neg)
Proof
  strip_tac >>
  `ifk_questions inputs visible armed pos neg SUBSET inputs CROSS visible` by
    (simp[SUBSET_DEF,FORALL_PROD,ifk_question_cell,ifk_eligible_def,IN_DEF]) >>
  metis_tac[SUBSET_FINITE,FINITE_CROSS]
QED

Theorem ifk_refine_decreases:
  FINITE inputs /\ FINITE visible /\
  (a,v) IN ifk_questions inputs visible armed pos neg ==>
  CARD (ifk_questions inputs visible armed (ifk_record pos bit a v)
          (ifk_record neg (~bit) a v)) <
  CARD (ifk_questions inputs visible armed pos neg)
Proof
  strip_tac >> irule CARD_PSUBSET >> simp[ifk_questions_finite,PSUBSET_MEMBER] >>
  assume_tac ifk_refine_questions >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

Triviality ifk_grade_kernel:
  EQC (λu v. g u = g v) x y <=> g x = g y
Proof
  eq_tac
  >- (map_every qid_spec_tac [`y`,`x`] >> ho_match_mp_tac EQC_INDUCTION >>
      simp[] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`λu v. g u = g v`,`x`,`y`] EQC_R) >> simp[]
QED

(* The name-valued existential in ifk_answer covers concrete clocks with
   any grade type. Relabel the promoted partition by class representatives. *)
Theorem ifk_name_grades:
  ?h:'a -> 'a.
    ifq_capture inputs visible h (ifk_live visible live) =
    ifq_capture inputs visible g live
Proof
  qexists_tac `ifk_grade (λu v. ifk_promote g live u = ifk_promote g live v)` >>
  irule EQ_TRANS >>
  qexists_tac `ifq_capture inputs visible (ifk_promote g live) (ifk_live visible live)` >>
  conj_tac >- simp[ifq_capture_def,ifp_footprint_def,ifk_grade_eq,ifk_grade_kernel] >>
  simp[ifk_promote_capture]
QED

Theorem ifk_observed_answer:
  ifk_screen inputs visible armed pos neg g live ==>
  ifk_answer inputs visible armed pos neg a v
    (SND (ifq_capture inputs visible g live) a v)
Proof
  strip_tac >>
  `?h. ifq_capture inputs visible (h:'a -> 'a) (ifk_live visible live) =
       ifq_capture inputs visible g live` by metis_tac[ifk_name_grades] >>
  rw[ifk_answer_def] >> qexistsl_tac [`h`, `ifk_live visible live`] >>
  fs[ifk_screen_def,ifk_live_def] >> metis_tac[]
QED

Theorem ifk_finished_agree:
  ifk_questions inputs visible armed pos neg = {} /\
  ifk_screen inputs visible armed pos neg g live /\
  ifk_screen inputs visible armed pos neg h more ==>
  ifp_agree inputs visible g live h more
Proof
  strip_tac >>
  `!a v. SND (ifq_capture inputs visible g live) a v =
         SND (ifq_capture inputs visible h more) a v` by
    (rpt gen_tac >>
     `ifk_answer inputs visible armed pos neg a v
       (SND (ifq_capture inputs visible g live) a v)` by
       (irule ifk_observed_answer >> simp[]) >>
     `ifk_answer inputs visible armed pos neg a v
       (SND (ifq_capture inputs visible h more) a v)` by
       (irule ifk_observed_answer >> simp[]) >>
     Cases_on `SND (ifq_capture inputs visible g live) a v` >>
     Cases_on `SND (ifq_capture inputs visible h more) a v` >> gvs[] >>
     qpat_x_assum `ifk_questions _ _ _ _ _ = {}`
       (mp_tac o Q.AP_TERM `λs. (a,v) IN s`) >> simp[ifk_questions_def]) >>
  simp[GSYM ifq_complete,ifq_capture_def,FUN_EQ_THM] >>
  fs[ifq_capture_def,ifk_screen_def] >> metis_tac[]
QED

Theorem ifk_finished_reconstruction:
  ifk_questions inputs visible armed pos neg = {} /\
  ifk_screen inputs visible armed pos neg g live ==>
  ifp_agree inputs visible g live (ifk_grade pos) (ifk_live visible armed)
Proof
  strip_tac >>
  drule ifk_promoted_fits >> strip_tac >> drule ifk_any_consistent >>
  metis_tac[ifk_canonical_fits,ifk_canonical_screen,ifk_finished_agree]
QED

Theorem ifk_query_experiment:
  ifk_eligible inputs visible armed a v /\
  ifk_screen inputs visible armed pos neg g live ==>
  (SND (ifq_capture inputs visible g live) a v <=> ~ifp_run g live [a] v)
Proof
  rw[ifk_eligible_def,ifk_screen_def,ifq_capture_def,ifp_footprint_def,
     ifp_run_def,ifp_fire_def] >> metis_tac[]
QED

(* Read a local capture as tickets only inside its own observation
   rectangle. Zeros inserted by projection outside the rectangle convey
   no negative evidence. *)
Definition ifk_cells_def:
  ifk_cells ins vis cut bit a v <=>
    ins a /\ vis v /\ (SND cut a v <=> bit)
End

Theorem ifk_local_screen:
  (!a. ins a ==> inputs a) /\ (!v. vis v ==> visible v) /\
  (!v. vis v ==> (local_live v <=> armed v)) /\
  cut = ifq_capture ins vis local_grade local_live ==>
  (ifk_screen inputs visible armed (ifk_cells ins vis cut T)
                                   (ifk_cells ins vis cut F) g live <=>
   (!v. visible v ==> (live v <=> armed v)) /\
   ifq_capture ins vis g live = cut)
Proof
  rw[ifk_screen_def,ifk_cells_def,ifq_capture_def,ifp_footprint_def,FUN_EQ_THM] >>
  metis_tac[]
QED

Theorem ifk_questions_exact:
  ifk_questions inputs visible armed pos neg = {} <=>
  !g:'a -> 'a. !live. !h:'a -> 'a. !more.
    ifk_screen inputs visible armed pos neg g live /\
    ifk_screen inputs visible armed pos neg h more ==>
    ifp_agree inputs visible g live h more
Proof
  eq_tac >- metis_tac[ifk_finished_agree] >>
  simp[EXTENSION,FORALL_PROD,ifk_questions_def,ifk_answer_def] >>
  metis_tac[ifq_complete]
QED
