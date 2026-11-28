Theory presentedClockPartitionRows
Ancestors presentedClockDeductions presentedClockObservation list pair option arithmetic

(* Generator ordinals and row references are zero based. Adjacent natural
   numbers denote the two directions of a generator. *)
Definition pcw_sign_def:
  pcw_sign k = (k MOD 2 = 0,k DIV 2)
End
Definition pcw_code_def:
  pcw_code (positive,g) = 2 * g + if positive then 0 else 1
End
Theorem pcw_sign_code[simp]:
  pcw_sign (pcw_code s) = s
Proof
  Cases_on `s` >> Cases_on `q` >> simp[pcw_code_def,pcw_sign_def,ADD_DIV_ADD_DIV]
QED
Theorem pcw_code_sign[simp]:
  pcw_code (pcw_sign k) = k
Proof
  `k MOD 2 < 2` by simp[] >>
  mp_tac (Q.SPEC `k` (MATCH_MP DIVISION (DECIDE “0 < 2”))) >>
  Cases_on `k MOD 2 = 0` >> simp[pcw_code_def,pcw_sign_def] >> decide_tac
QED

Definition pcw_relations_def:
  pcw_relations pairs =
    MAP (λ(u,v). (MAP pcw_sign u,MAP pcw_sign v)) pairs
End
Definition pcw_legal_def:
  pcw_legal m pairs =
    EVERY (λ(u,v). EVERY (λk. k DIV 2 < m) u /\ EVERY (λk. k DIV 2 < m) v) pairs
End

Triviality pcw_legal_word:
  !w. pco_legal (GENLIST I m) (MAP pcw_sign w) <=> EVERY (λk. k DIV 2 < m) w
Proof simp[pco_legal_def,EVERY_MAP,combinTheory.o_DEF,MEM_GENLIST,pcw_sign_def]
QED
Theorem pcw_legal_exact:
  pcw_legal m pairs <=>
    !u v. MEM (u,v) (pcw_relations pairs) ==>
      pco_legal (GENLIST I m) u /\ pco_legal (GENLIST I m) v
Proof
  simp[pcw_legal_def,pcw_relations_def,EVERY_MEM,MEM_MAP,FORALL_PROD,EXISTS_PROD] >>
  metis_tac[SIMP_RULE (srw_ss()) [EVERY_MEM] pcw_legal_word]
QED

(* The checker recomputes these endpoints from the reason. A raw record
   can only describe a seed or append one signed letter to an earlier edge. *)
Definition pcw_row_def:
  pcw_row [x;y;kind;a;b] =
    (if kind = 0 then SOME (PCPSeed a b,(x,y))
     else if kind = 1 then SOME (PCPSuffix a (pcw_sign b),(x,y))
     else NONE) /\
  pcw_row _ = NONE
End
Definition pcw_put_row_def:
  pcw_put_row (PCPSeed a b,(x,y)) = [x;y;0;a;b] /\
  pcw_put_row (PCPSuffix a s,(x,y)) = [x;y;1;a;pcw_code s]
End

Theorem pcw_row_round[simp]:
  pcw_row (pcw_put_row record) = SOME record
Proof
  PairCases_on `record` >> Cases_on `record0` >> simp[pcw_row_def,pcw_put_row_def]
QED

Theorem pcw_row_exact:
  pcw_row words = SOME record <=> words = pcw_put_row record
Proof
  reverse eq_tac >- simp[] >>
  Cases_on `words` >> simp[pcw_row_def] >>
  Cases_on `t` >> simp[pcw_row_def] >>
  Cases_on `t'` >> simp[pcw_row_def] >>
  Cases_on `t` >> simp[pcw_row_def] >>
  Cases_on `t'` >> simp[pcw_row_def] >>
  Cases_on `t` >> simp[pcw_row_def] >> rw[] >> gvs[pcw_put_row_def]
QED

Definition pcw_rows_def:
  pcw_rows [] = SOME ([],[]) /\
  pcw_rows (row::more) =
    case pcw_row row of NONE => NONE | SOME (reason,edge) =>
    case pcw_rows more of NONE => NONE | SOME (reasons,edges) =>
      SOME (reason::reasons,edge::edges)
End

Theorem pcw_rows_exact:
  !ws reasons edges. pcw_rows ws = SOME (reasons,edges) <=>
    LENGTH reasons = LENGTH edges /\ ws = MAP pcw_put_row (ZIP (reasons,edges))
Proof
  Induct >> rpt gen_tac >> Cases_on `reasons` >> Cases_on `edges` >>
  simp[pcw_rows_def,AllCaseEqs(),pcw_row_exact] >> metis_tac[]
QED
