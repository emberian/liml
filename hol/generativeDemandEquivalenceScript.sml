Theory generativeDemandEquivalence
Ancestors generativeDemandProgress generativeDemandCut generativeDemand
          list pair option arithmetic

Definition gde_events_def:
  gde_events = [(0n,0n,0n);(0,0,1);(1,0,0)]
End

Definition gde_diff_def:
  gde_diff g s t es <=>
    gd_observe (gd_replay g s es) <> gd_observe (gd_replay g t es)
End

Theorem gde_invalid_step:
  ~MEM e gde_events ==>
  gd_step g s e = if s = GDRevoked then GDRevoked else GDBad
Proof
  Cases_on `s` >> PairCases_on `e` >>
  simp[gde_events_def,gd_step_def,gd_warrant_def,DECIDE ``n <= 1 <=> n = 0 \/ n = 1``] >>
  rw[] >> gvs[]
QED

Theorem gde_header_revoked:
  gd_observe s = gd_observe GDRevoked <=> s = GDRevoked
Proof Cases_on `s` >> simp[gd_observe_def]
QED

Theorem gde_invalid_equal:
  gd_observe s = gd_observe t /\ ~MEM e gde_events ==>
  gd_step g s e = gd_step g t e
Proof
  strip_tac >> simp[gde_invalid_step] >>
  metis_tac[gde_header_revoked]
QED

Theorem gde_zero_equal:
  gd_remaining s = 0 /\ gd_remaining t = 0 /\ gd_observe s = gd_observe t ==> s = t
Proof Cases_on `s` >> Cases_on `t` >> simp[gd_remaining_def,gd_observe_def]
QED

Theorem gde_successor_bound:
  gd_remaining s <= SUC n ==> gd_remaining (gd_step g s e) <= n
Proof
  Cases_on `gd_active (gd_step g s e)`
  >- (drule gd_step_decreases >> decide_tac) >>
  gvs[gd_active_def,gd_remaining_def]
QED

(* A successful search returns a shortest observable difference. Equal
   lengths favor the left operand, preserving the given event order. *)
Definition gde_pick_def:
  gde_pick NONE y = y /\
  gde_pick (SOME x) NONE = SOME x /\
  gde_pick (SOME x) (SOME y) = SOME (if LENGTH x <= LENGTH y then x else y)
End

Definition gde_front_def:
  gde_front [] f = NONE /\
  gde_front (e::es) f =
    gde_pick (OPTION_MAP (CONS e) (f e)) (gde_front es f)
End

Definition gde_search_def:
  gde_search 0 g s t =
    (if gd_observe s = gd_observe t then NONE else SOME []) /\
  gde_search (SUC n) g s t =
    if s = t then NONE else
    if gd_observe s <> gd_observe t then SOME [] else
      gde_front gde_events (λe. gde_search n g (gd_step g s e) (gd_step g t e))
End

Definition gde_distinguish_def:
  gde_distinguish g s t = gde_search (MAX (gd_remaining s) (gd_remaining t)) g s t
End

Definition gde_shortest_def:
  (gde_shortest p NONE <=> !w. ~p w) /\
  (gde_shortest p (SOME w) <=> p w /\ (!v. p v ==> LENGTH w <= LENGTH v))
End

Theorem gde_pick_shortest:
  gde_shortest p x /\ gde_shortest q y ==>
  gde_shortest (λw. p w \/ q w) (gde_pick x y)
Proof
  Cases_on `x` >> Cases_on `y` >> simp[gde_shortest_def,gde_pick_def] >>
  rw[] >> gvs[] >> metis_tac[LESS_EQ_TRANS,NOT_LESS_EQUAL,LESS_IMP_LESS_OR_EQ]
QED

Definition gde_via_def:
  gde_via e p w <=> ?v. w = e::v /\ p v
End

Theorem gde_via_shortest:
  gde_shortest p x ==> gde_shortest (gde_via e p) (OPTION_MAP (CONS e) x)
Proof
  Cases_on `x` >> rw[gde_shortest_def,gde_via_def] >> gvs[]
QED

Definition gde_reaches_def:
  gde_reaches alphabet p w <=> ?e. MEM e alphabet /\ gde_via e (p e) w
End

Theorem gde_reaches_cons:
  gde_reaches (e::es) p = (λw. gde_via e (p e) w \/ gde_reaches es p w)
Proof simp[FUN_EQ_THM,gde_reaches_def] >> metis_tac[]
QED

Theorem gde_front_shortest:
  !alphabet. (!e. MEM e alphabet ==> gde_shortest (p e) (f e)) ==>
  gde_shortest (gde_reaches alphabet p) (gde_front alphabet f)
Proof
  Induct >> simp[gde_front_def,gde_shortest_def,gde_reaches_def] >>
  rw[gde_reaches_cons] >> irule gde_pick_shortest >> simp[gde_via_shortest]
QED

Theorem gde_diff_front:
  gd_observe s = gd_observe t ==>
  gde_diff g s t = gde_reaches gde_events (λe. gde_diff g (gd_step g s e) (gd_step g t e))
Proof
  strip_tac >> simp[FUN_EQ_THM,gde_reaches_def,gde_via_def] >>
  Cases >> simp[gde_diff_def,gd_replay_def] >>
  Cases_on `MEM h gde_events` >> simp[] >> metis_tac[gde_invalid_equal]
QED

Theorem gde_search_shortest:
  !n s t. gd_remaining s <= n /\ gd_remaining t <= n ==>
    gde_shortest (gde_diff g s t) (gde_search n g s t)
Proof
  Induct >> rpt strip_tac
  >- (Cases_on `gd_observe s = gd_observe t` >> simp[gde_search_def,gde_shortest_def,gde_diff_def,gd_replay_def] >>
      metis_tac[gde_zero_equal,LESS_EQ_0]) >>
  Cases_on `s = t` >> gvs[gde_search_def,gde_shortest_def,gde_diff_def] >>
  Cases_on `gd_observe s = gd_observe t`
  >- (simp[Once gde_diff_front] >> irule gde_front_shortest >>
      rw[] >> first_x_assum irule >> simp[gde_successor_bound]) >>
  simp[gde_shortest_def,gde_diff_def,gd_replay_def]
QED

Theorem gde_distinguish_correct:
  gde_shortest (gde_diff g s t) (gde_distinguish g s t)
Proof simp[gde_distinguish_def,gde_search_shortest]
QED

Theorem gde_distinguish_none:
  gde_distinguish g s t = NONE <=>
    !es. gd_observe (gd_replay g s es) = gd_observe (gd_replay g t es)
Proof
  mp_tac gde_distinguish_correct >>
  Cases_on `gde_distinguish g s t` >> simp[gde_shortest_def,gde_diff_def] >> metis_tac[]
QED

Theorem gde_distinguish_sound:
  gde_distinguish g s t = SOME es ==>
    gd_observe (gd_replay g s es) <> gd_observe (gd_replay g t es)
Proof metis_tac[gde_distinguish_correct,gde_shortest_def,gde_diff_def]
QED

Theorem gde_distinguish_shortest:
  gde_distinguish g s t = SOME es /\
    gd_observe (gd_replay g s v) <> gd_observe (gd_replay g t v) ==>
    LENGTH es <= LENGTH v
Proof metis_tac[gde_distinguish_correct,gde_shortest_def,gde_diff_def]
QED

Theorem gde_equivalence_step:
  gde_distinguish g s t = NONE ==>
  gde_distinguish g (gd_step g s e) (gd_step g t e) = NONE
Proof simp[gde_distinguish_none] >> metis_tac[gd_replay_def]
QED

Theorem gde_pick_some:
  gde_pick x y = SOME w ==> x = SOME w \/ y = SOME w
Proof Cases_on `x` >> Cases_on `y` >> simp[gde_pick_def] >> rw[] >> simp[]
QED

Theorem gde_front_some:
  !alphabet w. gde_front alphabet f = SOME w ==>
    ?e v. MEM e alphabet /\ f e = SOME v /\ w = e::v
Proof
  Induct >> simp[gde_front_def] >> rpt strip_tac >>
  drule gde_pick_some >> rw[] >> gvs[OPTION_MAP_EQ_SOME] >> metis_tac[]
QED

Theorem gde_search_canonical:
  !n s t w. gde_search n g s t = SOME w ==>
    EVERY (λe. MEM e gde_events) w /\ LENGTH w <= n
Proof
  Induct >> rw[gde_search_def] >> gvs[] >>
  drule gde_front_some >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem gde_distinguish_canonical:
  gde_distinguish g s t = SOME w ==>
    EVERY (λe. MEM e gde_events) w /\ LENGTH w <= MAX (gd_remaining s) (gd_remaining t)
Proof PURE_REWRITE_TAC [gde_distinguish_def] >> MATCH_ACCEPT_TAC gde_search_canonical
QED

(* When several shortest experiments work, the solver returns the first
   one in lexicographic order on numeric event triples. *)
Definition gde_first_def:
  (gde_first r p NONE <=> T) /\
  (gde_first r p (SOME w) <=>
     !v. p v /\ LENGTH v = LENGTH w ==> ~LLEX r v w)
End

Triviality gde_pick_first:
  gde_shortest p x /\ gde_shortest q y /\ gde_first r p x /\ gde_first r q y /\
  (!u v. p u /\ q v ==> ~LLEX r v u) ==>
  gde_first r (λw. p w \/ q w) (gde_pick x y)
Proof
  Cases_on `x` >> Cases_on `y` >> rw[gde_pick_def,gde_first_def,gde_shortest_def] >>
  gvs[] >> metis_tac[]
QED

Triviality gde_via_first:
  ~r e e /\ gde_first r p x ==> gde_first r (gde_via e p) (OPTION_MAP (CONS e) x)
Proof Cases_on `x` >> rw[gde_first_def,gde_via_def] >> gvs[]
QED

Triviality gde_front_cons_first:
  (!e. MEM e (h::alphabet) ==> gde_shortest (p e) (f e)) /\
  gde_first r (p h) (f h) /\ ~r h h /\
  (!e. MEM e alphabet ==> e <> h /\ ~r e h) /\
  gde_first r (gde_reaches alphabet p) (gde_front alphabet f) ==>
  gde_first r (gde_reaches (h::alphabet) p) (gde_front (h::alphabet) f)
Proof
  simp[gde_front_def,gde_reaches_cons] >> rpt strip_tac >>
  irule gde_pick_first >> simp[gde_via_shortest,gde_front_shortest,gde_via_first] >>
  rw[gde_reaches_def,gde_via_def] >> gvs[] >> metis_tac[]
QED

Definition gde_before_def:
  gde_before (tag:num,raw:num,a:num) (tag',raw',a') <=>
    tag < tag' \/ (tag = tag' /\ (raw < raw' \/ (raw = raw' /\ a < a')))
End

Triviality gde_events_first:
  (!e. MEM e gde_events ==> gde_shortest (p e) (f e) /\ gde_first gde_before (p e) (f e)) ==>
  gde_first gde_before (gde_reaches gde_events p) (gde_front gde_events f)
Proof
  simp[gde_events_def,DISJ_IMP_THM,FORALL_AND_THM] >> strip_tac >>
  rpt (irule gde_front_cons_first >> simp[DISJ_IMP_THM,FORALL_AND_THM,gde_before_def]) >>
  simp[gde_front_def,gde_first_def]
QED

Theorem gde_search_first:
  !n s t. gd_remaining s <= n /\ gd_remaining t <= n ==>
    gde_first gde_before (gde_diff g s t) (gde_search n g s t)
Proof
  Induct >> rpt strip_tac
  >- (rw[gde_search_def,gde_first_def] >> gvs[]) >>
  Cases_on `s = t` >> gvs[gde_search_def,gde_first_def] >>
  Cases_on `gd_observe s = gd_observe t`
  >- (simp[Once gde_diff_front] >> irule gde_events_first >>
      rw[] >> metis_tac[gde_search_shortest,gde_successor_bound]) >>
  simp[gde_first_def]
QED

Theorem gde_distinguish_first:
  gde_distinguish g s t = SOME es /\ LENGTH v = LENGTH es /\
  gd_observe (gd_replay g s v) <> gd_observe (gd_replay g t v) ==>
  ~LLEX gde_before v es
Proof
  `gde_first gde_before (gde_diff g s t) (gde_distinguish g s t)`
    by simp[gde_distinguish_def,gde_search_first] >>
  rw[] >> gvs[gde_first_def,gde_diff_def]
QED
