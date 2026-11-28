Theory chartSafetyOrbitCost
Ancestors chartSafetyOrbit list pair arithmetic

(* Count pending entries removed, fresh vertices expanded, and edge-list
   cells inspected by cso_peel. Seen-list membership is a separate cost. *)
Inductive csk_eval:
  (!edges seen. csk_eval edges [] seen seen 0 0 0) /\
  (!edges x todo seen out pops scans tests.
     MEM x seen /\ csk_eval edges todo seen out pops scans tests ==>
       csk_eval edges (x::todo) seen out (SUC pops) scans tests) /\
  (!edges x todo seen near rest out pops scans tests.
     ~MEM x seen /\ cso_peel x edges = (near,rest) /\
     csk_eval rest (near ++ todo) (x::seen) out pops scans tests ==>
       csk_eval edges (x::todo) seen out (SUC pops) (SUC scans) (LENGTH edges + tests))
End

Theorem csk_total:
  !edges todo seen. ?out pops scans tests. csk_eval edges todo seen out pops scans tests
Proof
  recInduct cso_search_ind >> conj_tac >- metis_tac[csk_eval_rules] >>
  rpt gen_tac >> strip_tac >> Cases_on `MEM x seen` >- metis_tac[csk_eval_rules] >>
  Cases_on `cso_peel x edges` >> metis_tac[csk_eval_rules]
QED

Theorem csk_cost:
  !edges todo seen out pops scans tests. csk_eval edges todo seen out pops scans tests ==>
    out = cso_search edges todo seen /\
    pops <= LENGTH edges + LENGTH todo /\ scans <= pops /\
    LENGTH out = LENGTH seen + scans /\ tests <= LENGTH edges * scans
Proof
  ho_match_mp_tac csk_eval_ind >> rpt conj_tac
  >- simp[cso_search_def]
  >- (rpt strip_tac >> simp[Once cso_search_def] >> decide_tac) >>
  rpt gen_tac >> strip_tac >> rename1 `cso_peel x edges = (near,rest)` >>
  `LENGTH near + LENGTH rest = LENGTH edges` by
    (mp_tac (Q.SPEC `edges` cso_peel_length) >> simp[]) >>
  `LENGTH rest * scans <= LENGTH edges * scans` by simp[] >>
  simp[Once cso_search_def,MULT_SUC] >> fs[] >> decide_tac
QED

Theorem csk_orbit_cost:
  ?pops tests. csk_eval edges [x] [] (cso_orbit edges x) pops (LENGTH (cso_orbit edges x)) tests /\
     pops <= SUC (LENGTH edges) /\ LENGTH (cso_orbit edges x) <= pops /\
     tests <= LENGTH edges * LENGTH (cso_orbit edges x)
Proof
  mp_tac (Q.ISPECL [`edges:(num # num) list`,`[x:num]`,`[]:num list`] csk_total) >> strip_tac >>
  drule csk_cost >> simp[GSYM cso_orbit_def] >> rpt strip_tac >>
  qexistsl_tac [`pops`,`tests`] >> gvs[] >> decide_tac
QED
