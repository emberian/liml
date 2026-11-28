Theory residentSubscription
Ancestors
  residentExecution requestMoveExecution vatWire vatTranslation residentExpr
  residentSource ml_translator list option arithmetic

(* Frozen carries the seven words of the question in the historical issue
   record. Live carries the receiving owner, branch, and fresh slot. *)
Datatype:
  rs_owner = RSFrozen (num list) | RSLive num num num
End

Datatype:
  rs_read = RSRead rs_owner (source_expr list) (num list)
End

Definition rs_operand_def:
  rs_operand env e n <=>
    AppReturns (LIST_TYPE NUM (8::LENGTH env::(FLAT env ++ compile_source e)))
               vat_wire_v (LIST_TYPE NUM [1;n])
End

Definition rs_admit_def:
  rs_admit q row <=>
    LENGTH q = 7 /\
    AppReturns (LIST_TYPE NUM (7::(q ++ row))) vat_wire_v (LIST_TYPE NUM [1])
End

Definition rs_address_def:
  rs_address env es addr <=> LENGTH es = 4 /\ LIST_REL (rs_operand env) es addr
End

Definition rs_claim_def:
  (rs_claim env (RSFrozen q) es row <=>
    rs_address env es (DROP 3 q) /\ rs_admit q row) /\
  (rs_claim env (RSLive c b s) es row <=>
    ?addr. rs_address env es addr /\ rs_admit ([c;b;s] ++ addr) row)
End

Definition rs_accept_def:
  rs_accept env (RSRead own es row) = rs_claim env own es row
End

Definition rs_row_def:
  rs_row (RSRead own es row) = row
End

Definition rs_terms_def:
  rs_terms (RSRead own es row) = es
End

Definition rs_chain_def:
  rs_chain env [] = T /\
  rs_chain env (r::rs) = (rs_accept env r /\ rs_chain (env ++ [rs_row r]) rs)
End

Theorem rs_operand_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  (rs_operand env e n <=> interpret env e = SOME n)
Proof
  strip_tac >> Cases_on `interpret env e` >>
  simp[rs_operand_def,worker_returns_exact,resident_wire_source]
QED

Theorem rs_admit_exact:
  rs_admit q row <=> LENGTH q = 7 /\ ?v. row = q ++ [v]
Proof
  Cases_on `LENGTH q = 7` >> simp[rs_admit_def,worker_returns_exact,wire_admit_row] >>
  Cases_on `admit_row q row` >> fs[admission_exact]
QED

Theorem rs_address_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  (rs_address env es addr <=>
   LENGTH es = 4 /\ LIST_REL (\e n. interpret env e = SOME n) es addr)
Proof
  strip_tac >>
  `rs_operand env = (\e n. interpret env e = SOME n)`
    by simp[FUN_EQ_THM,rs_operand_exact] >>
  simp[rs_address_def]
QED

Theorem rs_address_width:
  rs_address env es addr ==> LENGTH addr = 4
Proof rw[rs_address_def] >> metis_tac[LIST_REL_LENGTH]
QED

Theorem rs_frozen_exact:
  rs_claim env (RSFrozen q) es row <=>
    LENGTH q = 7 /\ rs_address env es (DROP 3 q) /\ ?v. row = q ++ [v]
Proof simp[rs_claim_def,rs_admit_exact] >> metis_tac[]
QED

Theorem rs_live_exact:
  rs_claim env (RSLive c b s) es row <=>
    ?addr v. rs_address env es addr /\ row = ([c;b;s] ++ addr) ++ [v]
Proof
  simp[rs_claim_def,rs_admit_exact] >>
  eq_tac >> strip_tac >- metis_tac[] >> qexists_tac `addr` >>
  imp_res_tac rs_address_width >> simp[] >> metis_tac[]
QED

Theorem rs_live_addressed:
  rs_claim env (RSLive c b s) es [c';b';s';w;r;m;a;v] <=>
    c = c' /\ b = b' /\ s = s' /\ rs_address env es [w;r;m;a]
Proof
  simp[rs_live_exact,
       SIMP_RULE (srw_ss()) [SNOC_APPEND] (Q.SPECL
         [`v`,`[w;r;m;a]`,`v0`,`addr`] SNOC_11)] >>
  metis_tac[]
QED

Theorem rs_frozen_addressed:
  rs_claim env (RSFrozen [c;b;s;w;r;m;a]) es [c';b';s';w';r';m';a';v] <=>
    c = c' /\ b = b' /\ s = s' /\ w = w' /\ r = r' /\ m = m' /\ a = a' /\
    rs_address env es [w;r;m;a]
Proof simp[rs_frozen_exact] >> metis_tac[]
QED

Theorem rs_claim_width:
  rs_claim env own es row ==> LENGTH row = 8
Proof
  Cases_on `own` >> simp[rs_claim_def,rs_admit_exact] >>
  rw[] >> simp[] >> fs[]
QED

Triviality rs_bank_snoc:
  (env ++ [row]) ++ rows = env ++ (row::rows)
Proof REWRITE_TAC[GSYM APPEND_ASSOC,APPEND]
QED

Theorem rs_chain_append:
  !xs env ys. rs_chain env (xs ++ ys) <=>
    rs_chain env xs /\ rs_chain (env ++ MAP rs_row xs) ys
Proof
  Induct >> rpt gen_tac >>
  ASM_REWRITE_TAC[APPEND,MAP,APPEND_NIL,rs_chain_def,rs_bank_snoc,CONJ_ASSOC]
QED

Theorem rs_chain_rows:
  !reads env. rs_chain env reads ==> EVERY (\row. LENGTH row = 8) (MAP rs_row reads)
Proof
  Induct >> simp[rs_chain_def] >> Cases_on `h` >>
  simp[rs_accept_def,rs_row_def] >> metis_tac[rs_claim_width]
QED
