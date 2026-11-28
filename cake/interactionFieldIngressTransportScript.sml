Theory interactionFieldIngressTransport
Ancestors interactionFieldIngressCut interactionFieldIngress fieldJournalExecution
          replyProtocolObservation fieldRegraftFlight interactionResident list pred_set option

(* Each receiving image polls its own ticket. A change of source, flight,
   histories, resident or address may invalidate the old byte string. *)
Definition ifx_native_def:
  ifx_native (a,p,flight,flat,pc,past,tape,base,port,tag,x) gift <=>
    IS_SOME (SND (ifg_turn (fj_machine a p flight) (ifg_machine flat) (pc,past,tape)
      (IFGInput (gift ++ base) (fj_machine a p flight base past []) port tag x)))
End

Definition ifx_exposes_def:
  ifx_exposes (a,p,flight,flat,pc,past,tape,base,port,tag,x) residual <=>
    ?G env origin r need addr event debt.
       frg_flight flight a = SOME (G,env,origin,r,need) /\ set need SUBSET set base /\
       rpo_at base (rpo_describe G env p past) = RPOOpen (RPOField addr) /\
       rpo_describe G env p (past ++ [x]) = SOME (event,debt) /\
       ifg_ready (FST (ifg_machine flat pc (RRMsg port tag [x]))) /\
       residual = FILTER (λf. ~MEM f base) debt
End

Theorem ifx_pin_exact:
  ifx_exposes pin owed ==> (ifx_native pin gift <=> set owed SUBSET set gift)
Proof
  PairCases_on `pin` >> rw[ifx_native_def,ifx_exposes_def] >>
  metis_tac[ifg_growth_exact]
QED

(* A translated donation may merge names or leave new obligations without
   an old preimage. The transport supplies one fixed supplement on every
   donation, representing evidence available to the receiving vat. *)
Definition ifx_transfer_def:
  ifx_transfer f repairs old fresh <=>
    !gift. ifx_native old gift ==> ifx_native fresh (MAP f gift ++ repairs)
End

Definition ifx_gap_def:
  ifx_gap f old_debt new_debt =
    FILTER (λfact. ~MEM fact (MAP f old_debt)) new_debt
End

Triviality ifx_cover:
  (!gift. set xs SUBSET set gift ==> set ys SUBSET set (MAP f gift ++ extras)) <=>
  set (ifx_gap f xs ys) SUBSET set extras
Proof
  eq_tac
  >- (disch_then (qspec_then `xs` mp_tac) >>
      simp[ifx_gap_def,SUBSET_DEF,MEM_FILTER,MEM_APPEND] >> metis_tac[]) >>
  simp[ifx_gap_def,SUBSET_DEF,MEM_FILTER,MEM_MAP,MEM_APPEND] >> metis_tac[]
QED

(* The universal quantifier ranges over every possible future donation.
   The residual of the old pin alone decides it. *)
Theorem ifx_transfer_exact:
  ifx_exposes old xs /\ ifx_exposes fresh ys ==>
  (ifx_transfer f repairs old fresh <=> set (ifx_gap f xs ys) SUBSET set repairs)
Proof
  strip_tac >>
  `(!gift. ifx_native old gift <=> set xs SUBSET set gift) /\
   (!gift. ifx_native fresh gift <=> set ys SUBSET set gift)` by metis_tac[ifx_pin_exact] >>
  pure_asm_rewrite_tac[ifx_transfer_def] >> MATCH_ACCEPT_TAC ifx_cover
QED

Theorem ifx_least_repair:
  ifx_exposes old xs /\ ifx_exposes fresh ys ==>
    ifx_transfer f (ifx_gap f xs ys) old fresh /\
    (!repairs. ifx_transfer f repairs old fresh ==> set (ifx_gap f xs ys) SUBSET set repairs)
Proof metis_tac[ifx_transfer_exact,SUBSET_REFL]
QED

Theorem ifx_obstruction:
  ifx_exposes old xs /\ ifx_exposes fresh ys /\ ~ifx_transfer f repairs old fresh ==>
  ifx_native old xs /\ ~ifx_native fresh (MAP f xs ++ repairs)
Proof
  strip_tac >> conj_tac >- metis_tac[ifx_pin_exact,SUBSET_REFL] >>
  `~(set (ifx_gap f xs ys) SUBSET set repairs)` by metis_tac[ifx_transfer_exact] >>
  `~(set ys SUBSET set (MAP f xs ++ repairs))` suffices_by metis_tac[ifx_pin_exact] >>
  fs[SUBSET_DEF,ifx_gap_def,MEM_FILTER,MEM_APPEND] >> metis_tac[]
QED

Theorem ifx_transfer_compose:
  ifx_transfer f repairs a b /\ ifx_transfer g extra b c ==>
  ifx_transfer (g o f) (MAP g repairs ++ extra) a c
Proof
  rw[ifx_transfer_def] >>
  `ifx_native c (MAP g (MAP f gift ++ repairs) ++ extra)` by metis_tac[] >>
  fs[MAP_APPEND,MAP_MAP_o,APPEND_ASSOC]
QED

(* An alignment can have several new cases for the same old case. A case
   born at this cut has no inherited donation and receives only repairs. *)
Definition ifx_case_def:
  ifx_case f repairs NONE fresh = ifx_native fresh repairs /\
  ifx_case f repairs (SOME old) fresh = ifx_transfer f repairs old fresh
End

Definition ifx_case_gap_def:
  ifx_case_gap f NONE ys = ys /\
  ifx_case_gap f (SOME xs) ys = ifx_gap f xs ys
End

Theorem ifx_case_exact:
  OPTREL ifx_exposes old prior /\ ifx_exposes fresh ys ==>
  (ifx_case f repairs old fresh <=> set (ifx_case_gap f prior ys) SUBSET set repairs)
Proof
  Cases_on `old` >> Cases_on `prior` >> simp[ifx_case_def,ifx_case_gap_def] >>
  metis_tac[ifx_transfer_exact,ifx_pin_exact]
QED

Definition ifx_family_debt_def:
  ifx_family_debt f indices priors later =
    {fact | ?i. i IN indices /\ MEM fact (ifx_case_gap f (priors i) (later i))}
End

Theorem ifx_family_exact:
  (!i. i IN indices ==> OPTREL ifx_exposes (old i) (priors i) /\
                        ifx_exposes (fresh i) (later i)) ==>
  ((!i. i IN indices ==> ifx_case f repairs (old i) (fresh i)) <=>
   ifx_family_debt f indices priors later SUBSET set repairs)
Proof
  strip_tac >>
  `!i. i IN indices ==> (ifx_case f repairs (old i) (fresh i) <=>
       set (ifx_case_gap f (priors i) (later i)) SUBSET set repairs)`
    by metis_tac[ifx_case_exact] >>
  fs[SUBSET_DEF,ifx_family_debt_def] >> metis_tac[]
QED

Theorem ifx_family_finite:
  (!i. i IN indices ==> OPTREL ifx_exposes (old i) (priors i) /\
                        ifx_exposes (fresh i) (later i)) ==>
  ((?repairs. !i. i IN indices ==> ifx_case f repairs (old i) (fresh i)) <=>
   FINITE (ifx_family_debt f indices priors later))
Proof
  strip_tac >>
  `!repairs. (!i. i IN indices ==> ifx_case f repairs (old i) (fresh i)) <=>
    ifx_family_debt f indices priors later SUBSET set repairs`
    by metis_tac[ifx_family_exact] >>
  asm_rewrite_tac[] >> metis_tac[SUBSET_REFL,FINITE_LIST_TO_SET,SET_TO_LIST_INV,SUBSET_FINITE]
QED
