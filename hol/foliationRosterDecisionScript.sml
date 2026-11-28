Theory foliationRosterDecision
Ancestors foliationHistoryLanguage interactionFoliationDecision interactionFoliationProbe
          list option pair sum arithmetic

(* A failed comparison contributes one observable coordinate. A successful
   comparison returns the concrete archive that can answer the entire tape. *)
Definition frd_collect_def:
  frd_collect compare [] = INR [] /\
  frd_collect compare (t::ts) =
    case compare t of NONE => INL t | SOME q =>
    case frd_collect compare ts of INL u => INL u | INR qs => INR (q::qs)
End

Theorem frd_match:
  !ts t. frd_collect compare ts = INL t ==> MEM t ts /\ compare t = NONE
Proof
  Induct >> simp[frd_collect_def] >> rpt gen_tac >>
  Cases_on `compare h` >> simp[] >>
  Cases_on `frd_collect compare ts` >> simp[] >> metis_tac[]
QED

Theorem frd_tape:
  !ts qs. frd_collect compare ts = INR qs ==>
    LENGTH qs = LENGTH ts /\
    (!t. MEM t ts ==> ?q. MEM q qs /\ compare t = SOME q) /\
    (!q. MEM q qs ==> ?t. MEM t ts /\ compare t = SOME q)
Proof
  Induct >> simp[frd_collect_def] >> rpt gen_tac >>
  Cases_on `compare h` >> simp[] >>
  Cases_on `frd_collect compare ts` >> simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED

Definition frd_check_def:
  frd_check ins ports g l grade live roster =
    frd_collect (λt. ifd_first g l (grade t) (live t) ins ports) roster
End

Theorem frd_winning_archive:
  frd_check ins ports g l grade live roster = INL t ==>
    MEM t roster /\ ifp_agree (λa. MEM a ins) (λv. MEM v ports) g l (grade t) (live t)
Proof simp[frd_check_def] >> strip_tac >> imp_res_tac frd_match >> gvs[ifd_exact]
QED

Triviality frd_first_facts:
  ifd_first g l (grade t) (live t) ins ports = SOME q ==>
    fh_short (λa. MEM a ins) (λv. MEM v ports) q /\
    fh_probe grade live t q <> (λ(word,v). ifp_run g l word v) q
Proof
  Cases_on `q` >> simp[fh_short_def,fh_probe_def] >>
  strip_tac >> drule ifd_witness >> simp[]
QED

Theorem frd_replay_obstruction:
  frd_check ins ports g l grade live roster = INR qs ==>
  LENGTH qs = LENGTH roster /\
  EVERY (fh_short (λa. MEM a ins) (λv. MEM v ports)) qs /\
  ~fh_report (λt. MEM t roster) (fh_probe grade live) qs
      (MAP (λ(word,v). ifp_run g l word v) qs)
Proof
  simp[frd_check_def] >> strip_tac >> drule frd_tape >> simp[] >> strip_tac >>
  conj_tac
  >- (pure_rewrite_tac[EVERY_MEM] >> metis_tac[frd_first_facts]) >>
  pure_rewrite_tac[fh_report_def,MAP_EQ_f] >> BETA_TAC >>
  metis_tac[frd_first_facts]
QED
