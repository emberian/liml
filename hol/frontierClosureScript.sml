Theory frontierClosure
Ancestors frontierReplay list rich_list alist pair option arithmetic

(* A fact can include its owner, historical key, value and evidence. A rule
   fires when all its premises have been observed. A denial specifies a
   finite conjunction that no legal cut may contain. *)
Definition fc_closed_def:
  fc_closed rules held <=>
    !body head. MEM (body,head) rules /\ EVERY held body ==> held head
End

Definition fc_enabled_def:
  fc_enabled facts row <=> EVERY (\a. MEM a facts) (FST row)
End

(* A fired rule stays satisfied as facts grow, so it can be removed. One
   unit of fuel per input rule suffices even for cyclic rule sets. *)
Definition fc_saturate_def:
  fc_saturate 0 rules facts = facts /\
  fc_saturate (SUC n) rules facts =
    case FIND (fc_enabled facts) rules of
      NONE => facts
    | SOME row => fc_saturate n (FILTER (\r. r <> row) rules) (SND row::facts)
End

Definition fc_close_def:
  fc_close rules facts = fc_saturate (LENGTH rules) rules facts
End

Triviality fc_find_none:
  !rows. (FIND P rows = NONE) <=> !r. MEM r rows ==> ~P r
Proof
  Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality fc_find_some:
  !rows r. FIND P rows = SOME r ==> MEM r rows /\ P r
Proof
  Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality fc_drop:
  MEM row rules ==> LENGTH (FILTER (\r. r <> row) rules) < LENGTH rules
Proof
  strip_tac >> irule LENGTH_FILTER_LESS >> simp[EXISTS_MEM] >> metis_tac[]
QED

Triviality fc_saturate_extends:
  !n rules facts x. MEM x facts ==> MEM x (fc_saturate n rules facts)
Proof
  Induct >> simp[fc_saturate_def] >> rpt gen_tac >>
  Cases_on `FIND (fc_enabled facts) rules` >> simp[] >> metis_tac[MEM]
QED

Triviality fc_saturate_sound:
  !n rules facts. fc_closed rules held /\ EVERY held facts ==>
    EVERY held (fc_saturate n rules facts)
Proof
  Induct >> simp[fc_saturate_def] >> rpt gen_tac >>
  Cases_on `FIND (fc_enabled facts) rules` >> simp[] >> strip_tac >>
  rename1 `FIND _ _ = SOME row` >> Cases_on `row` >>
  first_x_assum irule >> simp[fc_closed_def,MEM_FILTER] >>
  fs[fc_closed_def,EVERY_MEM] >>
  drule fc_find_some >> simp[fc_enabled_def,EVERY_MEM] >> metis_tac[]
QED

Triviality fc_stuck_closed:
  FIND (fc_enabled facts) rules = NONE ==> fc_closed rules (\a. MEM a facts)
Proof
  rewrite_tac[fc_find_none,fc_closed_def] >> rpt strip_tac >>
  qpat_x_assum `!r. _` (qspec_then `(body,head)` mp_tac) >>
  asm_rewrite_tac[fc_enabled_def,FST]
QED

Triviality fc_restore_row:
  fc_closed (FILTER (\r. r <> (p,h)) rs) held /\ held h ==> fc_closed rs held
Proof
  simp[fc_closed_def,MEM_FILTER] >> rpt strip_tac >> metis_tac[PAIR_EQ]
QED

Triviality fc_saturate_closed:
  !n rules facts. LENGTH rules <= n ==>
    fc_closed rules (\a. MEM a (fc_saturate n rules facts))
Proof
  Induct
  >- (simp[fc_closed_def]) >>
  rpt gen_tac >> strip_tac >> simp[fc_saturate_def] >>
  Cases_on `FIND (fc_enabled facts) rules` >> simp[]
  >- (metis_tac[fc_stuck_closed]) >>
  rename1 `FIND _ _ = SOME row` >> Cases_on `row` >>
  rename1 `FIND _ _ = SOME (prem,head)` >>
  `MEM (prem,head) rules` by metis_tac[fc_find_some] >>
  `LENGTH (FILTER (\r. r <> (prem,head)) rules) <= n`
      by (drule fc_drop >> simp[] >> decide_tac) >>
  first_x_assum (drule_then (qspec_then `head::facts` mp_tac)) >>
  simp[] >> strip_tac >>
  `MEM head (fc_saturate n (FILTER (\r. r <> (prem,head)) rules) (head::facts))`
    by (irule fc_saturate_extends >> simp[]) >>
  irule fc_restore_row >> qexistsl_tac [`head`,`prem`] >> simp[]
QED

Theorem fc_least_closure:
  (!x. MEM x facts ==> MEM x (fc_close rules facts)) /\
  fc_closed rules (\x. MEM x (fc_close rules facts)) /\
  (!held. fc_closed rules held /\ EVERY held facts ==> EVERY held (fc_close rules facts))
Proof
  simp[fc_close_def,fc_saturate_extends,fc_saturate_closed,fc_saturate_sound]
QED

Triviality fc_ext:
  MEM x xs ==> MEM x (fc_close rules xs)
Proof
  metis_tac[fc_least_closure]
QED

Triviality fc_under:
  (!y. MEM y xs ==> MEM y (fc_close rules zs)) ==>
  !x. MEM x (fc_close rules xs) ==> MEM x (fc_close rules zs)
Proof
  strip_tac >>
  `fc_closed rules (\a. MEM a (fc_close rules zs))` by metis_tac[fc_least_closure] >>
  `EVERY (\a. MEM a (fc_close rules zs)) xs` by simp[EVERY_MEM] >>
  `EVERY (\a. MEM a (fc_close rules zs)) (fc_close rules xs)`
     by metis_tac[fc_least_closure] >>
  fs[EVERY_MEM]
QED

(* Merge modules independently under a common law, then saturate their
   outputs together. This gives exactly the closure of their original
   observations, including rules whose premises span the two modules. *)
Theorem fc_compose:
  MEM x (fc_close laws (fc_close laws left ++ fc_close laws right)) <=>
  MEM x (fc_close laws (left ++ right))
Proof
  `!y. MEM y (fc_close laws left) ==> MEM y (fc_close laws (left ++ right))`
     by (match_mp_tac fc_under >> gen_tac >> strip_tac >> irule fc_ext >> simp[]) >>
  `!y. MEM y (fc_close laws right) ==> MEM y (fc_close laws (left ++ right))`
     by (match_mp_tac fc_under >> gen_tac >> strip_tac >> irule fc_ext >> simp[]) >>
  `!y. MEM y (left ++ right) ==>
      MEM y (fc_close laws (fc_close laws left ++ fc_close laws right))`
    by (gen_tac >> strip_tac >> irule fc_ext >> fs[MEM_APPEND] >> metis_tac[fc_ext]) >>
  `!y. MEM y (fc_close laws left ++ fc_close laws right) ==> MEM y (fc_close laws (left ++ right))`
    by (simp[MEM_APPEND] >> metis_tac[]) >>
  metis_tac[fc_under]
QED

Definition fc_held_def:
  fc_held db (q,a) <=> db q = SOME a
End

Definition fc_safe_def:
  fc_safe denials held <=>
    EVERY (\body. ~EVERY held body) denials
End

Definition fc_legal_def:
  fc_legal laws denials db <=>
    fc_closed laws (fc_held db) /\ fc_safe denials (fc_held db)
End

Definition fc_accept_def:
  fc_accept laws denials facts <=>
    let rows = fc_close laws facts in
      EVERY (fc_held (ALOOKUP rows)) rows /\
      fc_safe denials (\a. MEM a rows)
End

Triviality fc_functional_lookup:
  (!q a b. MEM (q,a) rows /\ MEM (q,b) rows ==> a = b) ==>
  EVERY (fc_held (ALOOKUP rows)) rows
Proof
  simp[EVERY_MEM,FORALL_PROD,fc_held_def] >> rpt strip_tac >>
  Cases_on `ALOOKUP rows p_1` >> fs[ALOOKUP_NONE,MEM_MAP,EXISTS_PROD] >>
  metis_tac[ALOOKUP_MEM]
QED

Triviality fc_lookup_iff:
  EVERY (fc_held (ALOOKUP rows)) rows ==>
  fc_held (ALOOKUP rows) = (\a. MEM a rows)
Proof
  simp[EVERY_MEM,FORALL_PROD,FUN_EQ_THM,fc_held_def] >> metis_tac[ALOOKUP_MEM]
QED

(* This returns a concrete least partial database. A missing row in the
   result is unresolved. An archived observation of absence is a positive
   atom such as (q,NONE), whose lookup returns SOME NONE. *)
Theorem fc_construct:
  fc_accept laws denials facts ==>
  fc_legal laws denials (ALOOKUP (fc_close laws facts)) /\
  EVERY (fc_held (ALOOKUP (fc_close laws facts))) facts
Proof
  rewrite_tac[fc_accept_def,fc_legal_def,LET_THM] >> strip_tac >>
  `fc_held (ALOOKUP (fc_close laws facts)) = (\a. MEM a (fc_close laws facts))`
      by metis_tac[fc_lookup_iff] >>
  asm_rewrite_tac[] >> simp[EVERY_MEM] >> metis_tac[fc_least_closure]
QED

Triviality fc_safe_mono:
  (!x. p x ==> q x) /\ fc_safe d q ==> fc_safe d p
Proof
  pure_rewrite_tac[fc_safe_def,EVERY_MEM] >> BETA_TAC >> metis_tac[]
QED

Theorem fc_extension_exact:
  (?db. fc_legal laws denials db /\ EVERY (fc_held db) facts) <=>
  fc_accept laws denials facts
Proof
  eq_tac >> strip_tac >| [
    fs[fc_legal_def] >>
    `EVERY (fc_held db) (fc_close laws facts)` by metis_tac[fc_least_closure] >>
    simp[fc_accept_def,LET_THM] >> conj_tac
    >- (irule fc_functional_lookup >> fs[EVERY_MEM,FORALL_PROD,fc_held_def] >>
        metis_tac[SOME_11]) >>
    irule fc_safe_mono >> qexists_tac `fc_held db` >> fs[EVERY_MEM],
    metis_tac[fc_construct]
  ]
QED

Theorem fc_forced_observations:
  fc_accept laws denials facts ==>
  (MEM row (fc_close laws facts) <=>
   !db. fc_legal laws denials db /\ EVERY (fc_held db) facts ==> fc_held db row)
Proof
  strip_tac >> eq_tac >| [
    simp[fc_legal_def] >> metis_tac[fc_least_closure,EVERY_MEM],
    disch_then (qspec_then `ALOOKUP (fc_close laws facts)` mp_tac) >>
    imp_res_tac fc_construct >> fs[fc_accept_def,LET_THM] >> metis_tac[fc_lookup_iff]
  ]
QED

(* Two vats can agree on their whole common domain and both be legal on
   their own, yet a combined policy can infer a denial. *)
Theorem fc_disjoint_local_obstruction:
  let laws = [([(0n,T);(1,T)],(2,T))];
      denials = [[(2,T)]]
  in fc_accept laws denials [(0,T)] /\
     fc_accept laws denials [(1,T)] /\
     ~fc_accept laws denials [(0,T);(1,T)]
Proof
  EVAL_TAC
QED

Triviality fc_replay_valid:
  af_valid db tape <=> EVERY (fc_held db) tape
Proof
  simp[af_valid_mem,EVERY_MEM,FORALL_PROD,fc_held_def]
QED

Triviality fc_family_valid:
  !ids. EVERY (fc_held db) (FLAT (MAP tape ids)) <=>
        !i. MEM i ids ==> af_valid db (tape i)
Proof
  Induct >> simp[fc_replay_valid] >> metis_tac[]
QED

Theorem fc_adaptive_family:
  (?db. fc_legal laws denials db /\
        !i. MEM i ids ==> af_run (step i) db (start i) (tape i) (atcut i)) <=>
  fc_accept laws denials (FLAT (MAP tape ids)) /\
  !i. MEM i ids ==> af_control (step i) (start i) (tape i) = SOME (atcut i)
Proof
  rewrite_tac[GSYM fc_extension_exact,fc_family_valid,af_run_def] >>
  metis_tac[]
QED

(* A charter can make one vat's checked fact sufficient to replay a
   different vat's observation. For consistent evidence this test decides
   exactly when all legal cuts supporting it reach the saved continuation. *)
Theorem fc_causal_certificate:
  fc_accept laws denials evidence /\ af_control step s tape = SOME stop ==>
  ((!db. fc_legal laws denials db /\ af_valid db evidence ==>
           af_run step db s tape stop) <=>
   EVERY (\row. MEM row (fc_close laws evidence)) tape)
Proof
  strip_tac >> asm_rewrite_tac[af_run_def,fc_replay_valid] >>
  `!row. MEM row (fc_close laws evidence) <=>
     !db. fc_legal laws denials db /\ EVERY (fc_held db) evidence ==> fc_held db row`
     by metis_tac[fc_forced_observations] >>
  pop_assum mp_tac >> pure_rewrite_tac[EVERY_MEM] >> BETA_TAC >> metis_tac[]
QED
