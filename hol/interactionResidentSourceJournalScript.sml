Theory interactionResidentSourceJournal
Ancestors interactionResidentReplay interactionResident list option pred_set pair

(* The source trace runs only the source transition. It records the issuing
   control and the full message before advancing, even across loops. *)
Definition rrj_trace_def:
  rrj_trace adv s [] = SOME (s,[]) /\
  rrj_trace adv s ((m:rr_msg)::ms) =
    case adv s m of NONE => NONE | SOME u =>
      case rrj_trace adv u ms of NONE => NONE | SOME (v,rows) =>
        SOME (v,(s,m)::rows)
End

Definition rrj_pack_def:
  rrj_pack pack (rows : ('s # rr_msg) list) = MAP (λ(s,m). (pack s,m)) rows
End

Definition rrj_sim_def:
  rrj_sim good pack adv code <=>
    !s. good s ==> !m.
      rr_advance code (pack s) m = OPTION_MAP pack (adv s m) /\
      !v. adv s m = SOME v ==> good v
End

Triviality rrj_fits:
  rr_advance code pc m = SOME q ==> rrt_fits code pc m
Proof
  Cases_on `m` >> simp[rr_advance_def,rr_offer_def,rrt_fits_def] >>
  Cases_on `oEL pc code` >> simp[] >> Cases_on `x` >> simp[rr_reply_def] >>
  rw[] >> gvs[]
QED

Theorem rrj_trace_good:
  !t s v rows. rrj_sim good pack adv code /\ good s /\
    rrj_trace adv s t = SOME(v,rows) ==> good v
Proof
  Induct >> simp[rrj_trace_def] >> rpt gen_tac >>
  Cases_on `adv s h` >> simp[] >> Cases_on `rrj_trace adv x t` >> simp[] >>
  PairCases_on `x'` >> simp[] >> metis_tac[rrj_sim_def]
QED

Theorem rrj_path_map:
  !t s. rrj_sim good pack adv code /\ good s ==>
    rrt_path (rrt_fits code) (rr_advance code) (pack s) t =
    OPTION_MAP (λ(v,rows). (pack v,rrj_pack pack rows)) (rrj_trace adv s t)
Proof
  Induct >- simp[rrt_path_def,rrj_trace_def,rrj_pack_def] >>
  rpt strip_tac >>
  `rr_advance code (pack s) h = OPTION_MAP pack (adv s h)` by metis_tac[rrj_sim_def] >>
  Cases_on `adv s h` >> fs[rrj_trace_def,rrt_path_def] >>
  `good x` by metis_tac[rrj_sim_def] >>
  `rrt_fits code (pack s) h` by metis_tac[rrj_fits] >>
  simp[] >> Cases_on `rrj_trace adv x t` >> simp[] >>
  PairCases_on `x'` >> simp[rrj_pack_def]
QED

Theorem rrj_path_exact:
  rrj_sim good pack adv code /\ good s ==>
  (rrt_path (rrt_fits code) (rr_advance code) (pack s) tape = SOME(pc,used) <=>
   ?v rows. rrj_trace adv s tape = SOME(v,rows) /\ good v /\
            pc = pack v /\ used = rrj_pack pack rows)
Proof
  strip_tac >>
  `rrt_path (rrt_fits code) (rr_advance code) (pack s) tape =
   OPTION_MAP (λ(v,rows). (pack v,rrj_pack pack rows)) (rrj_trace adv s tape)`
    by metis_tac[rrj_path_map] >>
  simp[] >>
  Cases_on `rrj_trace adv s tape` >> simp[] >>
  PairCases_on `x` >> simp[] >> metis_tac[rrj_trace_good]
QED

Theorem rrj_audit_exact:
  rrj_sim good pack adv code /\ good s ==>
  (rrt_audit code (pack s) allowed tape = RRTDone pc <=>
   rr_valid code /\ pack s < LENGTH code /\
   ?v rows. rrj_trace adv s tape = SOME(v,rows) /\ good v /\ pc = pack v /\
            set (rrj_pack pack rows) SUBSET set allowed)
Proof simp[rrt_audit_exact] >> metis_tac[rrj_path_exact]
QED

Theorem rrj_replay_exact:
  rrj_sim good pack adv code /\ good s ==>
  (rrt_replay code (pack s) tape = RRTDone pc <=>
   rr_valid code /\ pack s < LENGTH code /\
   ?v rows. rrj_trace adv s tape = SOME(v,rows) /\ good v /\ pc = pack v)
Proof simp[rrt_replay_exact] >> metis_tac[rrj_path_exact]
QED
