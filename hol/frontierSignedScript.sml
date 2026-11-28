Theory frontierSigned
Ancestors frontierReplay frontierNative list pred_set pair option

(* A resident may branch on the failure to observe a particular successful
   receipt. An additional fact can invalidate that historical answer. The
   question includes the complete expected result, not only its value word.
   Eligible means the proposed receipt can be produced at some cut; the
   historical Boolean can still be false. *)
Definition afn_eligible_def:
  afn_eligible (q,r) <=> afn_success r /\ ?fs. afn_observe fs q = SOME r
End

Definition afn_poll_def:
  afn_poll cut e = SOME (afn_observe cut (FST e) = SOME (SND e))
End

Definition afn_yes_facts_def:
  afn_yes_facts [] = [] /\
  afn_yes_facts ((e,b)::t) =
    if b then afn_require e ++ afn_yes_facts t else afn_yes_facts t
End

Definition afn_absences_def:
  afn_absences [] = [] /\
  afn_absences ((e,b)::t) =
    if b then afn_absences t else afn_require e :: afn_absences t
End

Triviality afn_poll_one:
  afn_eligible e ==>
  afn_poll gs e = SOME (set (afn_require e) SUBSET set gs)
Proof Cases_on `e` >> simp[afn_eligible_def,afn_poll_def] >> metis_tac[afn_observe_one]
QED

Triviality afn_bad_subset:
  ~(set ds SUBSET set gs) <=> ?f. MEM f ds /\ ~MEM f gs
Proof simp[SUBSET_DEF]
QED

Triviality afn_valid_cons:
  af_valid db ((e,b)::t) <=> db e = SOME b /\ af_valid db t
Proof simp[af_valid_def]
QED

(* Demand normal form for signed, value-dependent observations. Each
   rejected query contributes a disjunction of possible missing facts. *)
Theorem afn_poll_valid:
  !t. EVERY (λz. afn_eligible (FST z)) t ==>
  (af_valid (afn_poll gs) t <=>
   set (afn_yes_facts t) SUBSET set gs /\
   EVERY (λds. ?f. MEM f ds /\ ~MEM f gs) (afn_absences t))
Proof
  Induct >- simp[af_valid_def,afn_yes_facts_def,afn_absences_def] >>
  Cases_on `h` >> simp[Once EVERY_DEF] >> strip_tac >>
  Cases_on `r` >>
  simp[afn_valid_cons,afn_yes_facts_def,afn_absences_def,afn_poll_one,
       afn_bad_subset] >> metis_tac[]
QED

Theorem afn_signed_regraft:
  af_control step start t = SOME stop /\ EVERY (λz. afn_eligible (FST z)) t ==>
  (af_run step (afn_poll gs) start t stop <=>
   set (afn_yes_facts t) SUBSET set gs /\
   EVERY (λds. ?f. MEM f ds /\ ~MEM f gs) (afn_absences t))
Proof simp[af_run_def] >> metis_tac[afn_poll_valid]
QED

(* A common cut for the historical choices exists exactly when their
   forced-positive facts leave at least one blocker for each rejection.
   If it exists, the union of the recorded positive demands realizes it. *)
Theorem afn_common_cut:
  af_control step start t = SOME stop /\ EVERY (λz. afn_eligible (FST z)) t ==>
  ((?gs. af_run step (afn_poll gs) start t stop) <=>
    EVERY (λds. ?f. MEM f ds /\ ~MEM f (afn_yes_facts t)) (afn_absences t))
Proof
  strip_tac >> simp[afn_signed_regraft] >> eq_tac
  >- (simp[SUBSET_DEF,EVERY_MEM] >> metis_tac[])
  >> strip_tac >> qexists_tac `afn_yes_facts t` >> simp[]
QED

Theorem afn_common_least:
  af_run step (afn_poll gs) start t stop /\ EVERY (λz. afn_eligible (FST z)) t ==>
  af_run step (afn_poll (afn_yes_facts t)) start t stop /\
  set (afn_yes_facts t) SUBSET set gs
Proof
  strip_tac >> `af_control step start t = SOME stop` by fs[af_run_def] >>
  metis_tac[afn_common_cut,afn_signed_regraft,SUBSET_REFL]
QED

(* Intrinsic eligibility has a finite decision procedure. Asking the
   checker against the proposed receipt's own extracted facts suffices;
   there is no search through past environments. *)
Theorem afn_eligible_at_own_cut:
  afn_eligible e <=>
  afn_success (SND e) /\ afn_observe (afn_require e) (FST e) = SOME (SND e)
Proof
  Cases_on `e` >> simp[afn_eligible_def] >> metis_tac[afn_observe_one,SUBSET_REFL]
QED

Definition afn_screen_def:
  afn_screen t = FILTER (λz. afn_eligible (FST z)) t
End

Triviality afn_unavailable:
  afn_success (SND e) /\ ~afn_eligible e ==> afn_poll gs e = SOME F
Proof Cases_on `e` >> simp[afn_eligible_def,afn_poll_def] >> metis_tac[]
QED

Triviality afn_poll_screen:
  EVERY (λz. afn_success (SND (FST z))) t ==>
  (af_valid (afn_poll gs) t <=>
   EVERY (λz. SND z ==> afn_eligible (FST z)) t /\
   af_valid (afn_poll gs) (afn_screen t))
Proof
  Induct_on `t` >- simp[af_valid_def,afn_screen_def] >> gen_tac >>
  Cases_on `h` >> Cases_on `r` >> Cases_on `afn_eligible q` >>
  fs[afn_screen_def,afn_valid_cons,afn_unavailable] >> metis_tac[afn_unavailable,SOME_11]
QED

(* Arbitrary claims of successful receipts, including intrinsically bad
   signatures and mismatched clock words. An impossible claim can only
   yield a recorded NO and creates no fact obligation. *)
Theorem afn_signed_complete:
  af_control step start t = SOME stop /\ EVERY (λz. afn_success (SND (FST z))) t ==>
  (af_run step (afn_poll gs) start t stop <=>
   EVERY (λz. SND z ==> afn_eligible (FST z)) t /\
   set (afn_yes_facts (afn_screen t)) SUBSET set gs /\
   EVERY (λds. ?f. MEM f ds /\ ~MEM f gs) (afn_absences (afn_screen t)))
Proof
  strip_tac >>
  `EVERY (λz. afn_eligible (FST z)) (afn_screen t)` by
    simp[EVERY_MEM,afn_screen_def,MEM_FILTER] >>
  simp[af_run_def,afn_poll_screen,afn_poll_valid]
QED
