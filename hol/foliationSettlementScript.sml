Theory foliationSettlement
Ancestors
  regraftGuard fiberEvidence foliationClock list pred_set

(* Compute the settlement premise from the named demands at the active cut
   and the owner's admitted statements. The resident cannot supply it as a
   grant or as a self-asserted Boolean. *)
Definition evidence_ready_def:
  evidence_ready universal demands facts =
    if universal then EVERY (\v. v = 1) (demand_mask demands facts)
    else MEM 1 (demand_mask demands facts)
End

Definition regraft_fiber_def:
  regraft_fiber universal demands facts captured current expected version active =
    regraft_decision captured current expected version active
      (evidence_ready universal demands facts)
End

Theorem evidence_ready_exact:
  evidence_ready universal demands facts <=>
    if universal then
      (!d. MEM d demands ==> ?f. MEM f facts /\ matches_demand d f)
    else (?d f. MEM d demands /\ MEM f facts /\ matches_demand d f)
Proof
  Cases_on `universal` >>
    simp[evidence_ready_def,mask_decides_all,mask_decides_some,universal_residual_exact,
         live_witness_def,witnessed_some_def,has_support_def] >> metis_tac[]
QED

Theorem regraft_fiber_exact:
  (regraft_fiber universal demands facts [w;a;k;e] [v;b;j;g] expected version active = 0 <=>
   w = v /\ a = b /\ k = j /\ e = g /\ active /\ expected = version /\
   (if universal then (!d. MEM d demands ==> ?f. MEM f facts /\ matches_demand d f)
    else (?d f. MEM d demands /\ MEM f facts /\ matches_demand d f)))
Proof
  simp[regraft_fiber_def,admit_regraft_iff,evidence_ready_exact]
QED

Theorem empty_universal_and_existential:
  regraft_fiber T [] facts [w;a;k;e] [w;a;k;e] version version T = 0 /\
  regraft_fiber F [] facts [w;a;k;e] [w;a;k;e] version version T = 4
Proof
  simp[regraft_fiber_def,evidence_ready_def,demand_mask_def,regraft_decision_def]
QED

(* A total historical universal gives an exact repair test on a new view.
   No subset assumption: removed obligations do not need to be revalidated.
   Claims at a changed immutable root are different demands. *)
Theorem universal_change_of_view:
  evidence_ready T historical facts ==>
  (evidence_ready T current facts <=>
    !d. MEM d current /\ ~MEM d historical ==>
        ?f. MEM f facts /\ matches_demand d f)
Proof
  simp[evidence_ready_exact] >> metis_tac[]
QED

Theorem current_witness_after_change:
  MEM d current /\ MEM f facts /\ matches_demand d f ==>
  evidence_ready F current facts
Proof
  simp[evidence_ready_exact] >> metis_tac[]
QED

(* A selected fiber can group several cut events using the driver's
   event-to-demand projection. A witness only depends on events selected
   by this clock at this level. *)
Theorem admitted_universal_on_cut:
  (regraft_fiber T (MAP observe (clock_cut level clock)) facts
       [w;a;k;e] [w;a;k;e] expected version active = 0 <=>
   active /\ expected = version /\
   (!event. MEM event (clock_cut level clock) ==>
      ?f. MEM f facts /\ matches_demand (observe event) f))
Proof
  simp[regraft_fiber_exact,MEM_MAP] >> metis_tac[]
QED

(* Historical facts, the proposed value, both views, and any newly learned
   evidence are arbitrary. After revocation even an immediately complete
   new fiber cannot induce a write through the captured token. *)
Theorem evidence_cannot_resurrect_revoked_write:
  let law = run_policy (F::edits) (epoch,was_active) in
    regraft_fiber mode current_demands (historical ++ learned)
      [w;a;k;epoch] [w;a;k;FST law] expected version (SND law) = 2 /\
    regraft_step [w;a;k;epoch] [w;a;k;FST law] expected (SND law)
      (evidence_ready mode current_demands (historical ++ learned)) replacement
      (version,old,historical) = (version,old,historical)
Proof
  simp[LET_THM,regraft_fiber_def,regraft_step_def,regraft_decision_def,policy_generation]
QED
