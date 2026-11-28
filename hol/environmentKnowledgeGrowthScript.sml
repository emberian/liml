Theory environmentKnowledgeGrowth
Ancestors environmentKnowledge derivedQueryCitation scopedOperationProgram
          sorting alist arithmetic list pair pred_set

(* Insertion constructs a new typed method at a fresh root. Supplying an
   old occupied key is outside the operation's registration judgment. *)
Definition ek_insert_def:
  ek_insert (k:num) (b:num) [] = [(k,b)] /\
  ek_insert k b (x::xs) =
    if FST x < k then x::ek_insert k b xs else (k,b)::x::xs
End

Theorem ek_insert_rows:
  !xs. set (ek_insert k b xs) = (k,b) INSERT set xs
Proof
  Induct >> simp[ek_insert_def] >> rw[] >> simp[pred_setTheory.EXTENSION] >> metis_tac[]
QED

Theorem ek_insert_keys:
  MEM y (MAP FST (ek_insert k b xs)) <=> y = k \/ MEM y (MAP FST xs)
Proof simp[MEM_MAP,ek_insert_rows] >> metis_tac[pairTheory.FST]
QED

Theorem ek_insert_canonical:
  !xs. SORTED $< (MAP FST xs) /\ ~MEM k (MAP FST xs) ==>
       SORTED $< (MAP FST (ek_insert k b xs)) /\
       set (ek_insert k b xs) = (k,b) INSERT set xs
Proof
  Induct >- simp[ek_insert_def] >>
  Cases_on `h` >> simp[ek_insert_rows,SORTED_EQ,transitive_LESS] >>
  strip_tac >> Cases_on `q < k` >>
  gvs[ek_insert_def,SORTED_EQ,transitive_LESS,ek_insert_keys] >>
  metis_tac[LESS_TRANS,LESS_CASES]
QED

Theorem ek_insert_lookup:
  !xs. ~MEM k (MAP FST xs) ==>
       ALOOKUP (ek_insert k b xs) q = if q = k then SOME b else ALOOKUP xs q
Proof
  Induct >- (Cases_on `q = k` >> gvs[ek_insert_def]) >>
  Cases_on `h` >> simp[ek_insert_def] >> rpt strip_tac >>
  rpt (IF_CASES_TAC >> gvs[])
QED

(* An earlier insertion moves a later hit or gap one slot. The outcome
   and its position therefore have different persistence conditions. *)
Theorem ek_insert_rank:
  !xs. ek_rank q (ek_insert k b xs) = ek_rank q xs + if k < q then 1 else 0
Proof
  Induct >> simp[ek_insert_def,ek_rank_def] >> rpt gen_tac >>
  rpt (IF_CASES_TAC >> gvs[ek_rank_def])
QED

(* Every typed hole has both possible extensions. The new root retains all
   earlier cells, even definite negatives, and settles the chosen hole. *)
Theorem ek_fill_gap:
  ek_good A xs /\ so_value A k /\ ek_find xs k = NONE ==>
  !b. let ys = ek_insert k (if b then 1 else 0) xs in
        ek_good A ys /\ ek_refines xs ys /\ ek_find ys k = SOME b /\
        (!q. q <> k ==> ek_find ys q = ek_find xs q) /\
        (!q. ek_rank q ys = ek_rank q xs + if k < q then 1 else 0)
Proof
  simp[ek_absent] >> strip_tac >> gen_tac >> simp[LET_THM,ek_insert_rank] >>
  fs[ek_good_def,ek_refines_def,EVERY_MEM] >>
  simp[ek_good_def,ek_refines_def,EVERY_MEM,ek_insert_rows,ek_find_def,
       ek_insert_lookup,ek_insert_canonical] >>
  Cases_on `b` >> gvs[FORALL_PROD,so_value_def,SUBSET_DEF] >> rw[] >> gvs[] >> metis_tac[]
QED

(* The publisher may expose the identical logical value on renewal, while a
   proof observer sees the changed origin in the primitive proof spine.
   qc_unique is only required on the graph's actual registered preimages. *)
Theorem ek_reissued_proof:
  ek_run A ty w tab g k = EKAnswer p a /\
  ek_run A ty w' tab' g' k = EKAnswer p b /\ (w <> w' \/ g <> g') /\
  qc_unique h pool /\ qc_held h pool (s,a,[]) /\ qc_held h pool (s,b,[]) ==>
  qc_statement_id h (s,a,[]) = qc_statement_id h (s,b,[]) /\
  qc_proof_id h (s,a,[]) <> qc_proof_id h (s,b,[])
Proof
  strip_tac >> `a <> b` by metis_tac[ek_receipt_pins_root] >>
  simp[qc_statement_id_def,qc_statement_def] >>
  metis_tac[qc_proof_exact,pairTheory.PAIR_EQ]
QED
