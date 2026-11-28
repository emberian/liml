Theory residentSubscriptionLocality
Ancestors residentSubscription residentSource residentExpr list option arithmetic pred_set

(* At an old row index the shared suffix is invisible; at a newer index
   both banks select the same row of that suffix, or both run out of rows. *)
Triviality rs_index_append:
  !env tail i. safe_index (env ++ tail) i =
    if i < LENGTH env then safe_index env i else safe_index tail (i - LENGTH env)
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `i` >> simp[safe_index_def] >>
  rpt IF_CASES_TAC >> gvs[] >> decide_tac
QED

Triviality rs_shared_suffix:
  LENGTH env = LENGTH alt /\
  (i < LENGTH env ==> read_field env i f = read_field alt i f) ==>
  read_field (env ++ suffix) i f = read_field (alt ++ suffix) i f
Proof
  strip_tac >> Cases_on `i < LENGTH env` >> gvs[read_field_def,rs_index_append]
QED

(* The scope bound excludes coordinates supplied by the future reads
   themselves. A source term contributes exactly the occurrences computed
   by source_reads, including both arms of strict SelectExpr. *)
Definition rs_agree_def:
  rs_agree env alt reads <=>
    LENGTH env = LENGTH alt /\
    !rd e i f. MEM rd reads /\ MEM e (rs_terms rd) /\
               i < LENGTH env /\ (i,f) IN source_reads e ==>
               read_field env i f = read_field alt i f
End

Theorem rs_operand_locality:
  EVERY (λrow. LENGTH row = 8) env /\ EVERY (λrow. LENGTH row = 8) alt /\
  LENGTH env = LENGTH alt /\
  (!i f. i < LENGTH env /\ (i,f) IN source_reads e ==>
         read_field env i f = read_field alt i f) ==>
  (rs_operand env e value <=> rs_operand alt e value)
Proof
  strip_tac >>
  `interpret env e = interpret alt e` by
    (irule interpret_reads_suffice >> rpt strip_tac >>
     mp_tac (Q.INST [`suffix` |-> `[]:num list list`] rs_shared_suffix) >>
     simp[] >> metis_tac[]) >>
  simp[rs_operand_exact]
QED

Triviality rs_claim_locality:
  EVERY (λrow. LENGTH row = 8) env /\ EVERY (λrow. LENGTH row = 8) alt /\
  LENGTH env = LENGTH alt /\
  (!e i f. MEM e es /\ i < LENGTH env /\ (i,f) IN source_reads e ==>
           read_field env i f = read_field alt i f) ==>
  (rs_claim env own es row <=> rs_claim alt own es row)
Proof
  strip_tac >>
  `!addr. LIST_REL (rs_operand env) es addr = LIST_REL (rs_operand alt) es addr` by
    (gen_tac >> irule LIST_REL_cong >> simp[] >> metis_tac[rs_operand_locality]) >>
  Cases_on `own` >> simp[rs_claim_def,rs_address_def]
QED

Triviality rs_agree_head:
  rs_agree env alt (rd::reads) /\
  EVERY (λrow. LENGTH row = 8) env /\ EVERY (λrow. LENGTH row = 8) alt ==>
  (rs_accept env rd <=> rs_accept alt rd)
Proof
  Cases_on `rd` >> simp[rs_agree_def,rs_accept_def,rs_terms_def] >>
  rpt strip_tac >> irule rs_claim_locality >> simp[] >> metis_tac[rs_terms_def]
QED

Triviality rs_agree_tail:
  rs_agree env alt (rd::reads) ==>
  rs_agree (env ++ [rs_row rd]) (alt ++ [rs_row rd]) reads
Proof
  rw[rs_agree_def] >> irule rs_shared_suffix >> simp[] >> metis_tac[]
QED

(* A changed capture can affect admission only through columns read by a
   future address. The new slot, frozen tickets and returned rows are fixed
   by the subscription. No validity assumption is imposed on future rows. *)
Theorem rs_chain_locality:
  !reads env alt.
    EVERY (λrow. LENGTH row = 8) env /\ EVERY (λrow. LENGTH row = 8) alt /\
    rs_agree env alt reads ==>
    (rs_chain env reads <=> rs_chain alt reads)
Proof
  Induct >- simp[rs_chain_def] >>
  rpt gen_tac >> strip_tac >>
  `rs_accept env h = rs_accept alt h` by metis_tac[rs_agree_head] >>
  Cases_on `rs_accept env h` >> gvs[rs_chain_def] >>
  `LENGTH (rs_row h) = 8` by
    (Cases_on `h` >> gvs[rs_accept_def,rs_row_def] >> metis_tac[rs_claim_width]) >>
  first_x_assum irule >> simp[] >> metis_tac[rs_agree_tail]
QED

(* After all replies have been admitted, a resident can observe its whole
   history. The continuation adds its own columns to the required agreement. *)
Theorem rs_continuation_locality:
  EVERY (λrow. LENGTH row = 8) env /\ EVERY (λrow. LENGTH row = 8) alt /\
  rs_agree env alt reads /\
  (!i f. i < LENGTH env /\ (i,f) IN source_reads e ==>
         read_field env i f = read_field alt i f) ==>
  ((rs_chain env reads /\ rs_operand (env ++ MAP rs_row reads) e value) <=>
   (rs_chain alt reads /\ rs_operand (alt ++ MAP rs_row reads) e value))
Proof
  strip_tac >>
  `rs_chain env reads = rs_chain alt reads` by metis_tac[rs_chain_locality] >>
  Cases_on `rs_chain env reads` >> gvs[] >>
  `EVERY (λrow. LENGTH row = 8) (MAP rs_row reads)` by metis_tac[rs_chain_rows] >>
  irule rs_operand_locality >> fs[rs_agree_def] >> rpt strip_tac >>
  irule rs_shared_suffix >> simp[] >> metis_tac[]
QED
