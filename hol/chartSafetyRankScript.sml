Theory chartSafetyRank
Ancestors chartSafetyFixpoint list rich_list option arithmetic pair

(* Short-circuit at the first matching natural among 0 through n. *)
Definition cs_first_def:
  (cs_first P 0 = if P 0 then SOME 0 else NONE) /\
  (cs_first P (SUC n) = if P 0 then SOME 0 else
      OPTION_MAP SUC (cs_first (λk. P (SUC k)) n))
End

Triviality cs_all_before_suc:
  (!k. k < SUC n ==> P k) <=> P 0 /\ !k. k < n ==> P (SUC k)
Proof
  eq_tac >> strip_tac >- (conj_tac >> rpt strip_tac >>
    first_x_assum irule >> simp[]) >>
  Cases >> simp[]
QED

Theorem cs_first_some:
  !P r. cs_first P n = SOME r <=>
    r <= n /\ P r /\ !k. k < r ==> ~P k
Proof
  Induct_on `n` >> rpt gen_tac >> Cases_on `r` >>
  simp[cs_first_def,cs_all_before_suc] >> rw[] >> simp[]
QED

Theorem cs_first_none:
  !P. cs_first P n = NONE <=> !k. k < SUC n ==> ~P k
Proof
  Induct_on `n`
  >- (simp[cs_first_def,Once cs_all_before_suc] >> rw[]) >>
  gen_tac >>
  mp_tac (Q.INST [`P` |-> `λk. ~P k`, `n` |-> `SUC n`] cs_all_before_suc) >>
  simp[cs_first_def] >> rw[] >> gvs[]
QED

Definition cs_rank_def:
  cs_rank arena i = cs_first (λn. ~MEM i (cs_round arena n)) (LENGTH arena)
End

Theorem cs_rank_some:
  cs_rank arena i = SOME r <=>
    r <= LENGTH arena /\ ~MEM i (cs_round arena r) /\
    !k. k < r ==> MEM i (cs_round arena k)
Proof simp[cs_rank_def,cs_first_some]
QED

Theorem cs_rank_none:
  cs_rank arena i = NONE <=> MEM i (cs_solve arena)
Proof
  simp[cs_rank_def,cs_first_none,cs_solve_def,GSYM LESS_EQ_IFF_LESS_SUC] >>
  metis_tac[LESS_EQ_REFL,cs_round_mono]
QED

Theorem cs_rank_zero:
  cs_rank arena i = SOME 0 <=> LENGTH arena <= i
Proof simp[cs_rank_some,cs_round_def,MEM_COUNT_LIST]
QED

Theorem cs_rank_by_round:
  n <= LENGTH arena ==>
  (~MEM i (cs_round arena n) <=> ?r. cs_rank arena i = SOME r /\ r <= n)
Proof
  strip_tac >> Cases_on `cs_rank arena i`
  >- (gvs[cs_rank_none,cs_solve_def] >> metis_tac[cs_round_mono]) >>
  fs[cs_rank_some] >> metis_tac[NOT_LESS_EQUAL,cs_round_mono]
QED

Theorem cs_rank_suc:
  cs_rank arena i = SOME (SUC n) ==>
  i < LENGTH arena /\ SUC n <= LENGTH arena /\ ~cs_accept (cs_round arena n) (EL i arena)
Proof
  simp[cs_rank_some,cs_round_def,cs_step_member] >> strip_tac >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[cs_round_def,MEM_COUNT_LIST]
QED

Triviality cs_bad_offer:
  n < LENGTH arena /\ ~cs_guard (cs_round arena n) xs ==>
  xs = [] \/ ?j k. MEM j xs /\ cs_rank arena j = SOME k /\ k < SUC n
Proof
  simp[cs_guard_def,EVERY_MEM] >> rpt strip_tac >> gvs[] >>
  metis_tac[cs_rank_by_round,LESS_IMP_LESS_OR_EQ,LESS_EQ_IFF_LESS_SUC]
QED

Theorem cs_rank_env:
  i < LENGTH arena /\ EL i arena = CSEnv xs /\ cs_rank arena i = SOME r ==>
  xs = [] \/ ?j k. MEM j xs /\ cs_rank arena j = SOME k /\ k < r
Proof
  rpt strip_tac >> Cases_on `r` >- (gvs[cs_rank_zero] >> decide_tac) >>
  drule cs_rank_suc >> simp[cs_accept_def] >> metis_tac[cs_bad_offer,LESS_EQ]
QED

Theorem cs_rank_action:
  i < LENGTH arena /\ EL i arena = CSAct moves /\ cs_rank arena i = SOME r /\
  MEM (a,xs) moves ==>
  xs = [] \/ ?j k. MEM j xs /\ cs_rank arena j = SOME k /\ k < r
Proof
  rpt strip_tac >> Cases_on `r` >- (gvs[cs_rank_zero] >> decide_tac) >>
  drule cs_rank_suc >> simp[cs_accept_def,EXISTS_MEM] >> strip_tac >>
  `~cs_guard (cs_round arena n) xs` by
    (first_x_assum (qspec_then `(a,xs)` mp_tac) >> simp[]) >>
  metis_tac[cs_bad_offer,LESS_EQ]
QED

Theorem cs_goal_wins:
  i < LENGTH arena /\ EL i arena = CSGoal ==> cs_rank arena i = NONE
Proof
  strip_tac >> Cases_on `cs_rank arena i` >> simp[] >>
  Cases_on `x` >- (gvs[cs_rank_zero] >> decide_tac) >>
  drule cs_rank_suc >> simp[cs_accept_def]
QED

Theorem cs_rank_one:
  i < LENGTH arena ==>
  (cs_rank arena i = SOME 1 <=> ~cs_accept (COUNT_LIST (LENGTH arena)) (EL i arena))
Proof
  strip_tac >> `1 <= LENGTH arena` by decide_tac >>
  simp[cs_rank_some,cs_round_compute,cs_step_member,MEM_COUNT_LIST]
QED

Theorem cs_dead_ends:
  i < LENGTH arena /\
  (EL i arena = CSLoss \/ EL i arena = CSEnv [] \/
   ?moves. EL i arena = CSAct moves /\ EVERY (λmove. SND move = []) moves) ==>
  cs_rank arena i = SOME 1
Proof
  strip_tac >> simp[cs_rank_one,cs_accept_def,cs_guard_def,EXISTS_MEM] >>
  gvs[EVERY_MEM] >> metis_tac[]
QED

(* At each environment node, or after any resident action, choose the first
   available successor of lower finite rank. The same reply works at every
   fuel bound and for every resident strategy. *)
Definition cs_lower_def:
  cs_lower (SOME (r:num)) (SOME k) = (k < r) /\
  cs_lower NONE other = F /\ cs_lower (SOME r) NONE = F
End

Definition cs_reply_def:
  cs_reply arena i xs = FIND (λj. cs_lower (cs_rank arena i) (cs_rank arena j)) xs
End

Triviality cs_find_member:
  !xs:num list. (?j. MEM j xs /\ P j) ==> ?j. FIND P xs = SOME j /\ MEM j xs /\ P j
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem cs_reply_lower:
  cs_rank arena i = SOME r /\ (?j k. MEM j xs /\ cs_rank arena j = SOME k /\ k < r) ==>
  ?j k. cs_reply arena i xs = SOME j /\ MEM j xs /\ cs_rank arena j = SOME k /\ k < r
Proof
  strip_tac >>
  mp_tac (Q.SPEC `xs` (Q.INST [`P` |-> `λj. cs_lower (cs_rank arena i) (cs_rank arena j)`]
     cs_find_member)) >>
  impl_tac >- (qexists_tac `j` >> simp[cs_lower_def]) >>
  simp[GSYM cs_reply_def] >> strip_tac >>
  Cases_on `cs_rank arena j'` >> gvs[cs_lower_def] >> metis_tac[]
QED

Definition cs_spoil_offer_def:
  cs_spoil_offer good reply xs <=>
    xs = [] \/ case reply of NONE => F | SOME j => MEM j xs /\ good j
End

(* Fuel counts inspected arena nodes. An out-of-range successor has already
   lost at fuel zero. An empty environment offer or empty chosen action
   ends in failure at the current node. A resident with no actions fails
   immediately as well. An incorrect adversarial choice cannot certify loss. *)
Definition cs_spoils_def:
  (cs_spoils arena reply 0 i <=> LENGTH arena <= i) /\
  (cs_spoils arena reply (SUC n) i <=>
    LENGTH arena <= i \/
    case EL i arena of
      CSLoss => T
    | CSGoal => F
    | CSEnv xs => cs_spoil_offer (cs_spoils arena reply n) (reply i xs) xs
    | CSAct moves => EVERY (λmove. cs_spoil_offer (cs_spoils arena reply n)
                                      (reply i (SND move)) (SND move)) moves)
End

Triviality cs_reply_spoils_offer:
  cs_rank arena i = SOME r /\ r <= SUC n /\
  (!j k. cs_rank arena j = SOME k /\ k <= n ==> good j) /\
  (xs = [] \/ ?j k. MEM j xs /\ cs_rank arena j = SOME k /\ k < r) ==>
  cs_spoil_offer good (cs_reply arena i xs) xs
Proof
  rw[cs_spoil_offer_def] >>
  mp_tac cs_reply_lower >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  strip_tac >> simp[] >>
  `k' <= n` by decide_tac >> metis_tac[]
QED

Theorem cs_spoils_by_rank:
  !i r. cs_rank arena i = SOME r /\ r <= n ==> cs_spoils arena (cs_reply arena) n i
Proof
  Induct_on `n` >- simp[cs_spoils_def,cs_rank_zero] >>
  rpt strip_tac >> Cases_on `i < LENGTH arena` >> simp[cs_spoils_def,NOT_LESS] >>
  Cases_on `EL i arena` >> simp[EVERY_MEM,FORALL_PROD]
  >- metis_tac[cs_goal_wins,NOT_SOME_NONE]
  >- (irule cs_reply_spoils_offer >> metis_tac[cs_rank_env]) >>
  rpt strip_tac >> irule cs_reply_spoils_offer >> metis_tac[cs_rank_action]
QED

Triviality cs_spoil_offer_refutes:
  (!j. good j ==> ~MEM j region) /\ cs_spoil_offer good reply xs ==> ~cs_guard region xs
Proof
  Cases_on `reply` >> simp[cs_spoil_offer_def,cs_guard_def,EVERY_MEM] >> metis_tac[]
QED

Theorem cs_spoils_reject:
  !i. cs_spoils arena reply n i ==> ~MEM i (cs_round arena n)
Proof
  Induct_on `n` >- simp[cs_spoils_def,cs_round_def,MEM_COUNT_LIST] >>
  gen_tac >> Cases_on `i < LENGTH arena` >>
  simp[cs_round_def,cs_step_member,cs_spoils_def,NOT_LESS] >>
  Cases_on `EL i arena` >> simp[cs_accept_def,EVERY_MEM,EXISTS_MEM] >>
  metis_tac[cs_spoil_offer_refutes]
QED

(* First rejection is the exact least budget sufficient for the adversary
   even when compared with all other positional reply functions. *)
Theorem cs_bounded_defeat:
  n <= LENGTH arena ==>
  ((?reply. cs_spoils arena reply n i) <=> cs_spoils arena (cs_reply arena) n i) /\
  (cs_spoils arena (cs_reply arena) n i <=> ?r. cs_rank arena i = SOME r /\ r <= n)
Proof
  metis_tac[cs_rank_by_round,cs_spoils_by_rank,cs_spoils_reject]
QED
