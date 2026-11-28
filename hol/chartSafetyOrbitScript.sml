Theory chartSafetyOrbit
Ancestors list rich_list pair arithmetic relation

Definition cso_step_def:
  cso_step (edges : (num # num) list) x y <=> MEM (x,y) edges \/ MEM (y,x) edges
End

(* Remove the incident edges in one traversal. A loop contributes one
   neighbor. Both endpoint occurrences of a parallel edge remain observable. *)
Definition cso_peel_def:
  cso_peel x [] = ([],[]) /\
  cso_peel x ((u,v)::edges) =
    let (near,rest) = cso_peel x edges in
    if u = x then (v::near,rest)
    else if v = x then (u::near,rest) else (near,(u,v)::rest)
End

Theorem cso_peel_length:
  !edges. LENGTH (FST (cso_peel x edges)) + LENGTH (SND (cso_peel x edges)) = LENGTH edges
Proof
  Induct >> simp[cso_peel_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `cso_peel x edges` >> simp[cso_peel_def] >> rw[] >> gvs[]
QED

Theorem cso_peel_spec:
  !edges. (!y. MEM y (FST (cso_peel x edges)) <=> cso_step edges x y) /\
          (!a b. MEM (a,b) (SND (cso_peel x edges)) <=>
                 MEM (a,b) edges /\ a <> x /\ b <> x)
Proof
  Induct >> simp[cso_peel_def,cso_step_def] >> gen_tac >> PairCases_on `h` >>
  Cases_on `cso_peel x edges` >> simp[cso_peel_def] >> rw[] >> gvs[cso_step_def] >> metis_tac[]
QED

Triviality cso_peel_cost:
  (near,rest) = cso_peel x edges ==> LENGTH rest + LENGTH near = LENGTH edges
Proof strip_tac >> pop_assum (assume_tac o SYM) >>
  mp_tac (Q.SPEC `edges` cso_peel_length) >> simp[]
QED

(* Each newly processed vertex consumes every remaining incident edge.
   Across the entire search at most one pending entry is added per edge.
   A duplicate pending entry only incurs the seen-list membership check. *)
Definition cso_search_def:
  cso_search edges [] seen = seen /\
  cso_search edges (x::todo) seen =
    if MEM x seen then cso_search edges todo seen
    else let (near,rest) = cso_peel x edges
         in cso_search rest (near ++ todo) (x::seen)
Termination
  WF_REL_TAC `measure (λ(es,todo,seen). LENGTH es + LENGTH todo)` >>
  rpt strip_tac >> simp[] >> imp_res_tac cso_peel_cost >> decide_tac
End

Definition cso_orbit_def:
  cso_orbit (edges : (num # num) list) x = cso_search edges [x] []
End
Definition cso_fixed_def:
  cso_fixed project edges x <=>
    EVERY (λy. project y <> project x \/ y = x) (cso_orbit edges x)
End
Definition cso_coherent_def:
  cso_coherent project edges x <=>
    ALL_DISTINCT (MAP project (cso_orbit edges x))
End

Triviality cso_peel_steps:
  cso_peel x edges = (near,rest) ==>
    (!y. MEM y near <=> cso_step edges x y) /\
    (!a b. cso_step rest a b <=> cso_step edges a b /\ a <> x /\ b <> x)
Proof
  strip_tac >> mp_tac (Q.SPEC `edges` cso_peel_spec) >> simp[] >>
  rw[cso_step_def] >> metis_tac[]
QED

Definition cso_closed_def:
  cso_closed edges p <=> !a b. cso_step edges a b /\ p a ==> p b
End
Definition cso_inert_def:
  cso_inert edges seen <=> !a b. MEM a seen ==> ~cso_step edges a b
End
Definition cso_spec_def:
  cso_spec edges todo seen out <=>
    (!v. MEM v todo \/ MEM v seen ==> MEM v out) /\
    cso_closed edges (λv. MEM v out) /\
    (!p. cso_closed edges p /\ EVERY p todo /\ EVERY p seen ==> EVERY p out)
End

Triviality cso_step_sym:
  cso_step edges u v ==> cso_step edges v u
Proof simp[cso_step_def,DISJ_COMM]
QED

Triviality cso_expand:
  cso_peel x edges = (near,rest) /\ cso_spec rest (near ++ todo) (x::seen) out ==>
    cso_spec edges (x::todo) seen out
Proof
  simp[cso_spec_def,cso_closed_def,EVERY_MEM] >>
  strip_tac >> drule cso_peel_steps >> strip_tac >> rpt conj_tac
  >- metis_tac[] >- metis_tac[cso_step_sym] >>
  rpt strip_tac >>
  qpat_x_assum `!P. _` (qspec_then `p` mp_tac) >> metis_tac[]
QED

Triviality cso_contract_seen:
  MEM x seen /\ cso_spec edges todo seen out ==> cso_spec edges (x::todo) seen out
Proof simp[cso_spec_def,EVERY_MEM] >> metis_tac[]
QED

Theorem cso_search_spec:
  !edges todo seen. cso_inert edges seen ==>
    cso_spec edges todo seen (cso_search edges todo seen)
Proof
  recInduct cso_search_ind >> conj_tac
  >- (simp[cso_search_def,cso_spec_def,cso_inert_def,cso_closed_def,EVERY_MEM] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> strip_tac >> rw[Once cso_search_def]
  >- metis_tac[cso_contract_seen] >>
  Cases_on `cso_peel x edges` >> gvs[] >> irule cso_expand >>
  qexistsl_tac [`q`,`r`] >> simp[] >>
  first_x_assum irule >> imp_res_tac cso_peel_steps >> gvs[cso_inert_def] >> metis_tac[]
QED

Theorem cso_search_distinct:
  !edges todo seen. ALL_DISTINCT seen ==> ALL_DISTINCT (cso_search edges todo seen)
Proof
  recInduct cso_search_ind >> conj_tac >- simp[cso_search_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> rw[Once cso_search_def] >>
  Cases_on `cso_peel x edges` >> gvs[]
QED

Theorem cso_orbit_distinct:
  ALL_DISTINCT (cso_orbit edges x)
Proof simp[cso_orbit_def,cso_search_distinct]
QED

Triviality cso_closed_rtc:
  cso_closed edges p ==> !u v. p u /\ RTC (cso_step edges) u v ==> p v
Proof simp[cso_closed_def] >> strip_tac >> match_mp_tac RTC_lifts_invariants >> metis_tac[]
QED
Triviality cso_closed_reach:
  cso_closed edges (RTC (cso_step edges) x)
Proof simp[cso_closed_def] >> metis_tac[RTC_RULES_RIGHT1]
QED

Theorem cso_reachable:
  MEM y (cso_orbit edges x) <=> RTC (cso_step edges) x y
Proof
  mp_tac (Q.SPECL [`edges`,`[x]`,`[]`] cso_search_spec) >>
  simp[cso_inert_def,cso_spec_def,GSYM cso_orbit_def,EVERY_MEM] >> strip_tac >>
  eq_tac >- (qpat_x_assum `!p. _` (qspec_then `RTC (cso_step edges) x` mp_tac) >>
             simp[cso_closed_reach]) >>
  drule cso_closed_rtc >> disch_then (qspecl_then [`x`,`y`] mp_tac) >> simp[]
QED

Theorem cso_fixed_exact:
  cso_fixed project edges x <=>
    !v. RTC (cso_step edges) x v /\ project v = project x ==> v = x
Proof simp[cso_fixed_def,EVERY_MEM,cso_reachable] >> metis_tac[]
QED

Triviality cso_projection_distinct:
  !xs. ALL_DISTINCT xs ==>
   (ALL_DISTINCT (MAP project xs) <=>
    !u v. MEM u xs /\ MEM v xs /\ project u = project v ==> u = v)
Proof Induct >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem cso_coherent_exact:
  cso_coherent project edges x <=>
    !u v. RTC (cso_step edges) x u /\ RTC (cso_step edges) x v /\
          project u = project v ==> u = v
Proof
  simp[cso_coherent_def,cso_projection_distinct,cso_orbit_distinct,cso_reachable]
QED
