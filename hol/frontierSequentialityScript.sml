Theory frontierSequentiality
Ancestors
  frontierContinuity frontierReplay arithmetic list option pair pred_set sum

(* Exact positive observations use a finite accepting interaction. A resident
   blocked on an unknown query cannot inspect another key in the same run. *)
Definition afq_accept_def:
  afq_accept step s d <=> ?t u. af_run step d s t u /\ step u = INL T
End

Theorem afq_accept_return:
  step s = INL r ==> (afq_accept step s d <=> r)
Proof
  rw[afq_accept_def] >> eq_tac >> strip_tac
  >- (Cases_on `t` >> fs[af_run_def,af_control_def,af_valid_def] >>
      PairCases_on `h` >> gvs[af_control_def,af_next_def]) >>
  qexists_tac `[]` >> simp[af_run_def,af_control_def,af_valid_def]
QED

Theorem afq_accept_query:
  step s = INR (q,k) ==>
    (afq_accept step s d <=> ?a. d q = SOME a /\ afq_accept step (k a) d)
Proof
  rw[afq_accept_def] >> eq_tac >> strip_tac
  >- (Cases_on `t`
      >- gvs[af_run_def,af_control_def] >>
      PairCases_on `h` >> fs[af_run_cons,af_next_def] >>
      BasicProvers.every_case_tac >> gvs[] >> metis_tac[]) >>
  qexists_tac `(q,a)::t` >> qexists_tac `u` >>
  simp[af_run_cons,af_next_def] >> metis_tac[]
QED

Theorem afq_accept_open:
  afc_open (afq_accept step s)
Proof
  simp[afq_accept_def,afc_open_def] >> metis_tac[afc_run_mono,afc_run_limit]
QED

Definition afq_checker_def:
  afq_checker NONE = INL F /\
  afq_checker (SOME []) = INL T /\
  afq_checker (SOME ((q,a)::tail)) =
    INR (q,λb. if b = a then SOME tail else NONE)
End

Theorem afq_check_tape:
  !t. afq_accept afq_checker (SOME t) d <=> af_valid d t
Proof
  Induct >- simp[afq_accept_return,afq_checker_def,af_valid_def] >>
  gen_tac >> PairCases_on `h` >>
  `afq_checker (SOME ((h0,h1)::t)) = INR (h0,λb. if b = h1 then SOME t else NONE)`
    by simp[afq_checker_def] >>
  drule afq_accept_query >> disch_then (qspec_then `d` (fn th => once_rewrite_tac[th])) >>
  Cases_on `d h0` >> simp[afq_accept_query,afq_checker_def,af_valid_def] >>
  Cases_on `x = h1` >> gvs[afq_accept_return,afq_checker_def,af_valid_def]
QED

Definition afq_archive_def:
  afq_archive k = MAP (λq. (q,THE (k q))) (SET_TO_LIST (afc_domain k))
End

Theorem afq_archive_exact:
  afc_compact k ==> (af_valid d (afq_archive k) <=> afc_le k d)
Proof
  simp[afc_compact_iff] >> strip_tac >>
  simp[af_valid_mem,afq_archive_def,MEM_MAP,afc_le_def] >>
  simp[afc_domain_def] >> eq_tac >> rpt strip_tac
  >- (first_x_assum (qspec_then `q` mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`q`,`a`] mp_tac) >> simp[]
QED

Theorem afq_open_choice:
  afc_open (λd. ?t. eligible t /\ afq_accept afq_checker (SOME t) d)
Proof
  simp[afc_open_def,afq_accept_def] >> metis_tac[afc_run_mono,afc_run_limit]
QED

(* This is a family of certificate-checking residents. The set eligible may be
   undecidable and one serial resident need not recognize its union. *)
Theorem afq_open_observers:
  afc_open P <=>
   ?eligible. !d. P d <=> ?t. eligible t /\ afq_accept afq_checker (SOME t) d
Proof
  eq_tac >> strip_tac
  >- (qexists_tac `λt. ?k. afc_compact k /\ P k /\ t = afq_archive k` >>
      gen_tac >> eq_tac >> strip_tac
      >- (drule_all afc_open_basis >> disch_then (qx_choose_then `k` strip_assume_tac) >>
          drule afc_basis_compact >> strip_tac >>
          qexists_tac `afq_archive k` >> simp[afq_check_tape,afq_archive_exact] >>
          metis_tac[]) >>
      gvs[afq_check_tape] >> `afc_le k d` by metis_tac[afq_archive_exact] >>
      metis_tac[afc_open_def]) >>
  `P = (λd. ?t. eligible t /\ afq_accept afq_checker (SOME t) d)` by simp[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_ACCEPT_TAC afq_open_choice
QED

Definition afq_any_def:
  afq_any (d:bool -> unit option) <=> ?q. d q = SOME ()
End

Theorem afq_any_open:
  afc_open afq_any
Proof
  rw[afc_open_def,afq_any_def]
  >- metis_tac[afc_le_def] >>
  metis_tac[afc_union_value,afc_value_def]
QED

(* Any nonconstant sequential observer has a single first question shared
   by all of its accepting cuts. There is no such question for parallel OR. *)
Theorem afq_first_question:
  ~afq_accept step s (λq. NONE) /\ (?d. afq_accept step s d) ==>
    ?q k. step s = INR (q,k) /\
          !d. afq_accept step s d ==> ?a. d q = SOME a
Proof
  strip_tac >> Cases_on `step s`
  >- metis_tac[afq_accept_return] >>
  PairCases_on `y` >> simp[] >> metis_tac[afq_accept_query]
QED

Theorem afq_no_serial_any:
  ~(?step s. !d. afq_accept step s d <=> afq_any d)
Proof
  strip_tac >>
  `~afq_accept step s (λq. NONE)` by simp[afq_any_def] >>
  `afq_accept step s (λq. SOME ())` by simp[afq_any_def] >>
  Cases_on `step s`
  >- metis_tac[afq_accept_return] >>
  PairCases_on `y` >>
  qabbrev_tac `other = λb:bool. if b = y0 then NONE else SOME ()` >>
  `afq_any other` by (pure_rewrite_tac[afq_any_def] >> qexists_tac `~y0` >> Cases_on `y0` >> simp[Abbr`other`]) >>
  `afq_accept step s other` by metis_tac[] >>
  `?a. other y0 = SOME a` by metis_tac[afq_accept_query] >>
  fs[Abbr`other`]
QED
