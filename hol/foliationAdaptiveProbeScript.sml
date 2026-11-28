Theory foliationAdaptiveProbe
Ancestors interactionFoliationProbe foliationHistoryLanguage list option pair

(* The policy sees its previous public bits. A selected segment is run
   from the currently reached state; reading a site consumes no probe. *)
Definition fap_play_def:
  fap_play 0 policy grade live past = [] /\
  fap_play (SUC k) policy grade live past =
    case policy past of NONE => [] | SOME (segment,site) =>
      let reached = ifp_run grade live segment; bit = reached site in
        bit :: fap_play k policy grade reached (past ++ [bit])
End

(* Decode one candidate full transcript, enforcing the same stopping rule.
   Each query is a replay from the initial archive, so it carries every
   preceding segment, including those chosen from earlier public replies. *)
Definition fap_queries_def:
  fap_queries 0 policy prefix past bits = (if bits = [] then SOME [] else NONE) /\
  fap_queries (SUC k) policy prefix past bits =
    case policy past of
      NONE => (if bits = [] then SOME [] else NONE)
    | SOME (segment,site) =>
        case bits of [] => NONE | b::bs =>
          let word = prefix ++ segment in
            OPTION_MAP (CONS (word,site))
               (fap_queries k policy word (past ++ [b]) bs)
End

Triviality fap_run_append:
  !prefix live. ifp_run grade (ifp_run grade live prefix) rest =
                ifp_run grade live (prefix ++ rest)
Proof Induct >> simp[ifp_run_def]
QED

Theorem fap_replay_exact:
  !fuel prefix past bits.
  (fap_play fuel policy (grade s) (ifp_run (grade s) (live s) prefix) past = bits <=>
   ?qs. fap_queries fuel policy prefix past bits = SOME qs /\
        MAP (fh_probe grade live s) qs = bits)
Proof
  Induct >- (simp[fap_play_def,fap_queries_def] >> Cases_on `bits` >> simp[]) >>
  rpt gen_tac >> Cases_on `policy past` >> Cases_on `bits` >>
  simp[fap_play_def,fap_queries_def] >>
  Cases_on `x` >> simp[LET_THM,OPTION_MAP_EQ_SOME,PULL_EXISTS,fh_probe_def,fap_run_append] >>
  Cases_on `ifp_run (grade s) (live s) (prefix ++ q) r = h` >> gvs[]
QED

(* The input and visibility restrictions on a policy carry over to the
   cumulative queries selected along each candidate transcript. *)
Theorem fap_in_scope:
  !fuel prefix past bits qs.
  (!history segment v. policy history = SOME (segment,v) ==>
                         EVERY inputs segment /\ visible v) /\
  EVERY inputs prefix /\ fap_queries fuel policy prefix past bits = SOME qs ==>
  EVERY (fh_permitted inputs visible) qs
Proof
  Induct >- (simp[fap_queries_def] >> rw[] >> gvs[]) >>
  rpt gen_tac >> Cases_on `policy past` >> Cases_on `bits` >>
  simp[fap_queries_def] >> Cases_on `x` >>
  simp[OPTION_MAP_EQ_SOME,LET_THM,PULL_EXISTS] >> rw[] >> gvs[fh_permitted_def] >>
  first_assum (qspecl_then [`past`,`q`,`r`] mp_tac) >>
  simp[] >> strip_tac >> simp[] >>
  first_x_assum (qspecl_then [`prefix ++ q`,`past ++ [h]`,`t`,`z`] mp_tac) >> simp[] >> metis_tac[]
QED

Theorem fap_single_image:
  (?s. source s /\ fap_play fuel policy (grade s) (live s) [] = bits) <=>
  ?qs. fap_queries fuel policy [] [] bits = SOME qs /\
       fh_report source (fh_probe grade live) qs bits
Proof
  simp_tac bool_ss [fh_report_def] >>
  metis_tac[fap_replay_exact,ifp_run_def]
QED

(* Inclusion of archive histories suffices for every allowed adaptive
   experiment along one route, even with infinitely many possible images. *)
Theorem fap_transport:
  fh_includes (fh_permitted inputs visible) old (fh_probe grade live)
              fresh (fh_probe otherGrade otherLive) /\
  (!h seg v. policy h = SOME(seg,v) ==> EVERY inputs seg /\ visible v) /\
  (?s. old s /\ fap_play fuel policy (grade s) (live s) [] = bits) ==>
  ?t. fresh t /\ fap_play fuel policy (otherGrade t) (otherLive t) [] = bits
Proof
  pure_rewrite_tac[fap_single_image,fh_includes_def] >> strip_tac >>
  qexists_tac `qs` >> simp[] >>
  `EVERY (fh_permitted inputs visible) qs` by metis_tac[fap_in_scope,EVERY_DEF] >>
  metis_tac[]
QED

(* Looking twice along one route and opening the archive twice differ.
   The first probe closes its own site. The second read has an empty
   segment but still sees the closed site on this route. *)
Theorem fap_reopen_difference:
  live v /\ policy [] = SOME ([v],v) /\ policy [F] = SOME ([],v) ==>
  fap_play (SUC (SUC 0)) policy grade live [] = [F;F] /\
  MAP (fh_probe (K grade) (K live) ()) [([v],v);([],v)] = [F;T]
Proof
  strip_tac >> PURE_REWRITE_TAC[fap_play_def] >>
  simp[fh_probe_def,ifp_run_def,ifp_fire_def,LET_THM]
QED
