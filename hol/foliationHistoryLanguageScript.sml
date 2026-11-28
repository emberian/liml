Theory foliationHistoryLanguage
Ancestors interactionFoliationProbe list rich_list pair option arithmetic

(* Replaying an archived image can answer many questions, including
   counterfactual probe prefixes. One image must witness the whole tape. *)
Definition fh_report_def:
  fh_report source read queries out <=>
    ?s. source s /\ MAP (read s) queries = out
End

Definition fh_match_def:
  fh_match visible a b <=> !q. visible q ==> a q = b q
End

Definition fh_includes_def:
  fh_includes visible old read fresh see <=>
    !qs out. EVERY visible qs /\ fh_report old read qs out ==>
             fh_report fresh see qs out
End

Theorem fh_includes_match:
  (!s. old s ==> ?t. fresh t /\ fh_match visible (read s) (see t)) ==>
  fh_includes visible old read fresh see
Proof
  simp[fh_includes_def,fh_report_def,fh_match_def,EVERY_MEM] >>
  metis_tac[MAP_EQ_f]
QED

(* A finite receiving roster bounds the number of coordinates needed to
   diagnose an old image with no matching target. Each coordinate may come
   from a different distinguisher; their answers all cite the same image. *)
Theorem fh_separating_tape:
  !roster. (!t. MEM t roster ==> ~fh_match visible f (see t)) ==>
    ?qs. EVERY visible qs /\ LENGTH qs <= LENGTH roster /\
         !t. MEM t roster ==> MAP f qs <> MAP (see t) qs
Proof
  Induct >- (simp[] >> qexists_tac `[]` >> simp[]) >>
  simp[DISJ_IMP_THM,FORALL_AND_THM] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  fs[fh_match_def] >> qexists_tac `q::qs` >> simp[] >> metis_tac[]
QED

Theorem fh_finite_exact:
  fh_includes visible old read (λt. MEM t roster) see <=>
  !s. old s ==> ?t. MEM t roster /\ fh_match visible (read s) (see t)
Proof
  reverse eq_tac >- (strip_tac >> irule fh_includes_match >> simp[]) >>
  rw[] >> CCONTR_TAC >> fs[] >>
  `?qs. EVERY visible qs /\ LENGTH qs <= LENGTH roster /\
        !t. MEM t roster ==> MAP (read s) qs <> MAP (see t) qs`
    by metis_tac[fh_separating_tape] >>
  fs[fh_includes_def,fh_report_def] >> metis_tac[]
QED

Theorem fh_finite_depth:
  fh_includes visible old read (λt. MEM t roster) see <=>
  !qs out. LENGTH qs <= LENGTH roster /\ EVERY visible qs /\ fh_report old read qs out ==>
    fh_report (λt. MEM t roster) see qs out
Proof
  eq_tac >- simp[fh_includes_def] >>
  simp[fh_finite_exact] >> rw[] >> CCONTR_TAC >> fs[] >>
  `?qs. EVERY visible qs /\ LENGTH qs <= LENGTH roster /\
        !t. MEM t roster ==> MAP (read s) qs <> MAP (see t) qs`
    by metis_tac[fh_separating_tape] >> fs[fh_report_def] >> metis_tac[]
QED

Theorem fh_postobserve:
  fh_report old (λs. third o read s) qs out <=>
    ?prior. fh_report old read qs prior /\ MAP third prior = out
Proof
  simp[fh_report_def] >> eq_tac >> strip_tac >> gvs[]
  >- (qexists_tac `MAP (read s) qs` >> simp[MAP_MAP_o] >> metis_tac[]) >>
  qexists_tac `s` >> simp[MAP_MAP_o]
QED

(* Conditioning on the archival name preserves its coupling to the answers,
   including the empty transcript, for which a source must still exist. *)
Theorem fh_pinned_replay:
  (!name. fh_includes visible (λs. old s /\ pin s = name) read
            (λt. MEM t roster /\ targetPin t = name) see) <=>
  !s. old s ==> ?t. MEM t roster /\ targetPin t = pin s /\
                     fh_match visible (read s) (see t)
Proof
  `!n. (λt. MEM t roster /\ targetPin t = n) =
       (λt. MEM t (FILTER (λu. targetPin u = n) roster))` by
    (simp[FUN_EQ_THM,MEM_FILTER] >> metis_tac[]) >>
  asm_rewrite_tac[] >> pure_rewrite_tac[fh_finite_exact] >>
  simp[MEM_FILTER] >> metis_tac[]
QED

Definition fh_probe_def:
  fh_probe grade live s (word,v) = ifp_run (grade s) (live s) word v
End

Definition fh_permitted_def:
  fh_permitted inputs visible (word,v) <=> EVERY inputs word /\ visible v
End

Definition fh_short_def:
  fh_short inputs visible (word,v) <=>
    LENGTH word <= 1 /\ EVERY inputs word /\ visible v
End

Theorem fh_probe_match:
  fh_match (fh_permitted inputs visible)
    (fh_probe grade live s) (fh_probe freshGrade freshLive t) <=>
  ifp_agree inputs visible (grade s) (live s) (freshGrade t) (freshLive t)
Proof simp[fh_match_def,fh_probe_def,fh_permitted_def,FORALL_PROD,ifp_agree_def]
QED

Theorem fh_short_match:
  fh_match (fh_short inputs visible)
    (fh_probe grade live s) (fh_probe freshGrade freshLive t) <=>
  ifp_agree inputs visible (grade s) (live s) (freshGrade t) (freshLive t)
Proof
  simp[fh_match_def,fh_probe_def,fh_short_def,FORALL_PROD] >>
  metis_tac[ifp_short_separator]
QED

(* The number of archived comparisons is bounded by the target roster.
   Each individual comparison need fire at most one port from its captured
   starting state, even if the original missing transcript had long words. *)
Theorem fh_probe_complete:
  fh_includes (fh_permitted inputs visible) old (fh_probe grade live)
              (λt. MEM t roster) (fh_probe freshGrade freshLive) <=>
  !qs out. LENGTH qs <= LENGTH roster /\ EVERY (fh_short inputs visible) qs /\
    fh_report old (fh_probe grade live) qs out ==>
    fh_report (λt. MEM t roster) (fh_probe freshGrade freshLive) qs out
Proof
  pure_rewrite_tac[GSYM fh_finite_depth,fh_finite_exact,fh_probe_match,fh_short_match] >> simp[]
QED

(* With infinitely many possible copies, matching every finite transcript
   can require a different target each time. A cutoff archive returns true
   until its horizon. No finite horizon implements the always-true source. *)
Theorem fh_unbounded_archive_horizon:
  fh_includes (K T) (λu:unit. T) (λu q:num. T) (λn:num. T) (λn q. q < n) /\
  ~(?n:num. fh_match (K T) (λq:num. T) (λq. q < n))
Proof
  conj_tac
  >- (rw[fh_includes_def,fh_report_def] >> qexists_tac `SUC (MAX_LIST qs)` >>
      simp[MAP_EQ_f] >> metis_tac[MAX_LIST_PROPERTY,LESS_EQ_IMP_LESS_SUC]) >>
  simp[fh_match_def] >> metis_tac[prim_recTheory.LESS_REFL]
QED
