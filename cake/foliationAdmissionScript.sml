Theory foliationAdmission
Ancestors
  vatWire foliationSettlement regraftGuard fiberEvidence observerRepair natFrames list

(* The same packet layout that an owner submits after resolving its view and
   reading its grant, version and accepted facts inside its local transaction. *)
Definition settlement_packet_def:
  settlement_packet universal captured current active base version ds facts =
    [12n; if universal then 0 else 1] ++ captured ++ current ++
    [if active then 1 else 0; base; version; LENGTH ds; LENGTH facts] ++
    (FLAT ds ++ FLAT facts)
End

Theorem no_zero_iff_every_one[local]:
  !ds. ~MEM 0 (demand_mask ds facts) <=>
       EVERY (\v. v = 1) (demand_mask ds facts)
Proof
  Induct >> simp[demand_mask_def] >> rw[] >> fs[demand_mask_def]
QED

Theorem mode_mask_agrees:
  mask_ready (if universal then 0 else 1) (demand_mask ds facts) =
  evidence_ready universal ds facts
Proof
  Cases_on `universal` >> simp[mask_ready_def,evidence_ready_def,no_zero_iff_every_one]
QED

Theorem wire_settlement_meaning:
  EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) facts ==>
  vat_wire (settlement_packet universal [w;a;k;e] [v;b;j;g] active base version ds facts) =
    1 :: regraft_fiber universal ds facts [w;a;k;e] [v;b;j;g] base version active ::
    demand_mask ds facts
Proof
  strip_tac >> Cases_on `universal` >>
    simp[settlement_packet_def,wire_settlement,regraft_fiber_def,
         mask_ready_def,evidence_ready_def,no_zero_iff_every_one]
QED

Theorem native_admission_iff:
  EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) facts ==>
  ((vat_wire (settlement_packet universal [w;a;k;e] [v;b;j;g] active base version ds facts) =
    1 :: 0 :: demand_mask ds facts) <=>
   w = v /\ a = b /\ k = j /\ e = g /\ active /\ base = version /\
   (if universal then (!d. MEM d ds ==> ?f. MEM f facts /\ matches_demand d f)
    else (?d f. MEM d ds /\ MEM f facts /\ matches_demand d f)))
Proof
  simp[wire_settlement_meaning,regraft_fiber_exact]
QED

Theorem native_revoked_with_mask:
  EVERY (\d. LENGTH d = 5) ds /\ EVERY (\f. LENGTH f = 8) (historical ++ learned) ==>
  let law = run_policy (F::edits) (e,originally) in
     vat_wire (settlement_packet mode [w;a;k;e] [w;a;k;FST law] (SND law) base version
               ds (historical ++ learned)) =
     1 :: 2 :: demand_mask ds (historical ++ learned)
Proof
  simp[LET_THM,wire_settlement_meaning,regraft_fiber_def,regraft_decision_def,
       policy_generation]
QED

Theorem native_empty_fiber:
  EVERY (\f. LENGTH f = 8) facts ==>
  vat_wire (settlement_packet T [w;a;k;e] [w;a;k;e] T ver ver [] facts) = [1;0] /\
  vat_wire (settlement_packet F [w;a;k;e] [w;a;k;e] T ver ver [] facts) = [1;4]
Proof
  simp[wire_settlement_meaning,empty_universal_and_existential,demand_mask_def]
QED

Theorem selected_demand_width[local]:
  view_members leaf level grp ranks edges catalog = SOME members ==>
  EVERY (\d. LENGTH d = 5) (MAP (DROP 2) members)
Proof
  Cases_on `valid_clock ranks edges /\ catalog_ok ranks catalog` >>
  simp[view_members_def] >> strip_tac >> gvs[] >>
  fs[catalog_ok_exact,EVERY_MEM] >> gen_tac >> disch_tac >>
  gvs[MEM_MAP,MEM_FILTER,PULL_EXISTS,LENGTH_DROP]
QED

(* The two executable calls compose. The same rows extracted by the checked
   observer are the sole source of semantic demands for the checked regraft.
   A changed rank, group, pinned root, or expected answer may change whether
   the old witnesses satisfy this predicate. *)
Theorem checked_foliation_regraft:
  EVERY (\row. LENGTH row = 7) catalog /\ EVERY (\f. LENGTH f = 8) facts /\
  view_members leaf level grp ranks edges catalog = SOME members ==>
  let ds = MAP (DROP 2) members in
    vat_wire (13::(if leaf then 1 else 0)::level::grp::LENGTH ranks::
       LENGTH edges::LENGTH catalog::(pack_pairs ranks ++ (pack_pairs edges ++ FLAT catalog))) =
       1::FLAT members /\
    ((vat_wire (settlement_packet universal [w;a;k;e] [v;b;j;g] active base version ds facts) =
       1::0::demand_mask ds facts) <=>
     w = v /\ a = b /\ k = j /\ e = g /\ active /\ base = version /\
     (if universal then
        (!r. MEM r catalog /\ selected_row leaf level grp ranks r ==>
             ?f. MEM f facts /\ matches_demand (DROP 2 r) f)
      else (?r f. MEM r catalog /\ selected_row leaf level grp ranks r /\
                  MEM f facts /\ matches_demand (DROP 2 r) f)))
Proof
  strip_tac >>
  `EVERY (\d. LENGTH d = 5) (MAP (DROP 2) members)` by metis_tac[selected_demand_width] >>
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >> conj_tac
  >- (mp_tac (Q.INST [`leafOnly` |-> `(leaf:bool)`] wire_view_members) >>
      asm_rewrite_tac[] >> simp[]) >>
  simp[native_admission_iff] >>
  `members = FILTER (selected_row leaf level grp ranks) catalog`
    by (Cases_on `valid_clock ranks edges /\ catalog_ok ranks catalog` >> gvs[view_members_def]) >>
  Cases_on `universal` >> simp[MEM_MAP,MEM_FILTER] >> metis_tac[]
QED
