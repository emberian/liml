Theory observationPlanLower
Ancestors sectionRouteStrategy observationPlanCheck list rich_list arithmetic option pair

(* Zero denotes lawful refusal. A positive answer SUC r commits to a
   particular common rank r. Successful full-intersection leaves can
   always make that commitment when their rank list is inhabited. *)
Definition opl_row_def:
  opl_row rows w = case oEL w rows of NONE => [] | SOME row => row
End
Definition opl_legal_def:
  (opl_legal rows w 0 <=> opl_row rows w = []) /\
  (opl_legal rows w (SUC r) <=> MEM r (opl_row rows w))
End
Definition opl_terminal_def:
  (opl_terminal rows [] <=> T) /\
  (opl_terminal rows (w::ws) <=>
     let first = opl_row rows w in
       if first = [] then EVERY (λv. opl_row rows v = []) ws
       else EXISTS (λr. EVERY (λv. MEM r (opl_row rows v)) ws) first)
End

Definition opl_allowed_def:
  opl_allowed n ws <=> op_increasing ws /\ EVERY (λw. w < 2 ** n) ws
End
Definition opl_node_ok_def:
  (opl_node_ok n [] <=> F) /\ (opl_node_ok n [d] <=> F) /\
  (opl_node_ok n (d::m::ws) <=> m < 2 ** n /\ opl_allowed n ws)
End
Definition opl_at_def:
  (opl_at budget live accept [] <=> F) /\
  (opl_at budget live accept [d] <=> F) /\
  (opl_at budget live accept (d::m::ws) <=>
     d = budget /\ ws = live /\ accept m)
End

(* A node proposes one expensive answer to each possible first question.
   A constant question gives no new partition. Its removal is valid even
   for a competing program that can ask it repeatedly (srs_bounded_exact). *)
Definition opl_refute_def:
  (opl_refute 0 read rows keys cert ws <=> ~opl_terminal rows ws) /\
  (opl_refute (SUC d) read rows keys cert ws <=>
     ~opl_terminal rows ws /\
     (EVERY (λk. ~srs_split read k ws) keys \/
      EXISTS (opl_at (SUC d) ws (λm. EVERY (λk.
        ~srs_split read k ws \/
        opl_refute d read rows keys cert (srs_part read k (op_bit k m) ws)) keys)) cert))
End
Definition opl_check_partial_def:
  opl_check_partial n rows present depth cert <=>
    LENGTH rows = 2 ** n /\ opl_allowed n present /\ EVERY (opl_node_ok n) cert /\
    case depth of 0 => T
    | SUC d => opl_refute d op_bit rows (COUNT_LIST n) cert present
End
Definition opl_check_def:
  opl_check n rows depth cert <=> opl_check_partial n rows (COUNT_LIST (LENGTH rows)) depth cert
End

Theorem opl_at_exists:
  !cert. EXISTS (opl_at d ws accept) cert <=>
    ?m. MEM (d::m::ws) cert /\ accept m
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `h` >> simp[opl_at_def] >>
  Cases_on `t` >> simp[opl_at_def] >> metis_tac[]
QED

Theorem opl_terminal_exact:
  opl_terminal rows ws <=> ?a. EVERY (λw. opl_legal rows w a) ws
Proof
  Cases_on `ws` >> simp[opl_terminal_def] >> rw[EXISTS_MEM]
  >> eq_tac >> strip_tac
  >- (qexists_tac `0` >> fs[opl_legal_def])
  >- (Cases_on `a` >> gvs[opl_legal_def] >> fs[])
  >- (qexists_tac `SUC r` >> fs[opl_legal_def])
  >> Cases_on `a` >> gvs[opl_legal_def] >> fs[] >> metis_tac[]
QED

Triviality opl_terminal_implied:
  srs_terminal (opl_legal rows) answers ws <> NONE ==> opl_terminal rows ws
Proof
  simp[srs_terminal_iff,opl_terminal_exact] >> Cases_on `ws` >> simp[] >> metis_tac[]
QED

Theorem opl_refute_sound:
  !d ws. opl_refute d read rows keys cert ws ==>
    srs_solve d read (opl_legal rows) keys answers ws = NONE
Proof
  Induct
  >- (simp[opl_refute_def,srs_solve_def] >> metis_tac[opl_terminal_implied]) >>
  gen_tac >> once_rewrite_tac[opl_refute_def] >>
  simp[opl_at_exists,EVERY_MEM] >> strip_tac >> CCONTR_TAC >>
  qpat_x_assum `~(_ = NONE)` (strip_assume_tac o REWRITE_RULE[srs_solve_step])
  >> TRY (drule opl_terminal_implied >> simp[] >> NO_TAC)
  >> qpat_x_assum `!k. MEM k keys ==> _` (qspec_then `k` mp_tac) >> simp[]
  >> Cases_on `op_bit k m` >> simp[] >> metis_tac[]
QED

Theorem opl_refute_competitors:
  opl_refute d read rows keys cert ws /\ j <= d ==>
  !tree. ~srs_wins j read (opl_legal rows) keys answers ws tree
Proof metis_tac[opl_refute_sound,srs_fuel_weaken,srs_bounded_exact]
QED

Theorem opl_partial_lower:
  opl_check_partial n rows present depth cert /\
  srs_wins j op_bit (opl_legal rows) (COUNT_LIST n) answers present tree ==> depth <= j
Proof
  Cases_on `depth` >> simp[opl_check_partial_def] >>
  metis_tac[opl_refute_competitors,arithmeticTheory.NOT_LESS_EQUAL,arithmeticTheory.LESS_EQ_IFF_LESS_SUC]
QED

Theorem opl_full_lower:
  opl_check n rows depth cert /\
  srs_wins j op_bit (opl_legal rows) (COUNT_LIST n) answers (COUNT_LIST (LENGTH rows)) tree ==>
  depth <= j
Proof simp[opl_check_def] >> metis_tac[opl_partial_lower]
QED
