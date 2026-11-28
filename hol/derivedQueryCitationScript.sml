Theory derivedQueryCitation
Ancestors
  frontierReplay list pred_set option pair arithmetic

(* The statement parameter is the tagged source/query/argument/type/value
   payload. The two kinds share one reference namespace at the receiver. *)
Datatype:
  qc_body = QCStatement 'a | QCProof num (num list) (num list)
End

Definition qc_unique_def:
  qc_unique h pool <=> !x y. x IN pool /\ y IN pool /\ h x = h y ==> x = y
End

(* Register against both old and current material. Multiplicity of the
   same preimage is harmless. The lookup substrate is the local graph. *)
Definition qc_register_def:
  qc_register h seen [] = SOME seen /\
  qc_register h seen (x::xs) =
    if EXISTS (λy. h y = h x /\ y <> x) seen then NONE
    else qc_register h (x::seen) xs
End

Theorem qc_unique_insert:
  qc_unique h (x INSERT r) <=>
    qc_unique h r /\ !y. y IN r /\ h y = h x ==> y = x
Proof simp[qc_unique_def] >> metis_tac[]
QED

Triviality qc_unique_subset:
  qc_unique tag whole /\ subpool SUBSET whole ==> qc_unique tag subpool
Proof simp[qc_unique_def,SUBSET_DEF] >> metis_tac[]
QED

Triviality qc_fresh:
  qc_unique tag (set seen) ==>
  (qc_unique tag (set (x::seen)) <=> ~EXISTS (λy. tag y = tag x /\ y <> x) seen)
Proof simp[qc_unique_insert,EXISTS_MEM,EVERY_MEM,combinTheory.o_DEF] >> metis_tac[]
QED

Triviality qc_rotate:
  set (x::xs) UNION set seen = set xs UNION set (x::seen)
Proof simp[EXTENSION] >> metis_tac[]
QED

Theorem qc_register_exact:
  !xs seen. qc_unique tag (set seen) ==>
    (IS_SOME (qc_register tag seen xs) <=> qc_unique tag (set xs UNION set seen))
Proof
  Induct >- simp[qc_register_def] >>
  rpt strip_tac >> pure_rewrite_tac[qc_register_def,qc_rotate] >>
  IF_CASES_TAC
  >- (simp[] >> strip_tac >>
      `qc_unique tag (set (h::seen))` by
        (irule qc_unique_subset >> qexists_tac `set xs UNION set (h::seen)` >> simp[]) >>
      metis_tac[qc_fresh]) >>
  first_x_assum irule >> metis_tac[qc_fresh]
QED

Definition qc_resolve_def:
  qc_resolve h pool ref = {x | x IN pool /\ h x = ref}
End

Theorem qc_resolve_missing:
  qc_resolve h pool i = {} <=> i NOTIN IMAGE h pool
Proof simp[qc_resolve_def,EXTENSION,IN_IMAGE] >> metis_tac[]
QED

Theorem qc_resolve_exact:
  qc_unique h pool <=> !x. x IN pool ==> qc_resolve h pool (h x) = {x}
Proof simp[qc_resolve_def,qc_unique_def,EXTENSION] >> metis_tac[]
QED

Theorem qc_resolve_possible:
  (?read. !x. x IN pool ==> read (h x) = SOME x) <=> qc_unique h pool
Proof
  simp[qc_unique_def] >> eq_tac
  >- (strip_tac >> metis_tac[SOME_11]) >>
  strip_tac >> qexists_tac `λi. if i IN IMAGE h pool then SOME (@x. x IN pool /\ h x = i) else NONE` >>
  rw[] >> gvs[IN_IMAGE] >> SELECT_ELIM_TAC >> metis_tac[]
QED

(* Each compressed vertex keeps the ordered child references, including
   repeated references. Both payloads are inserted in the receiving graph. *)
Definition qc_statement_def:
  qc_statement (s,origin:num list,kids:num list) = s
End

Definition qc_statement_id_def:
  qc_statement_id h node = h (QCStatement (qc_statement node))
End

Definition qc_proof_body_def:
  qc_proof_body h (s,o':num list,kids:num list) =
    QCProof (h (QCStatement s)) o' kids
End

Definition qc_proof_id_def:
  qc_proof_id h node = h (qc_proof_body h node)
End

Definition qc_held_def:
  qc_held h pool node <=>
    QCStatement (qc_statement node) IN pool /\ qc_proof_body h node IN pool
End

Theorem qc_statement_exact:
  qc_unique h pool /\ qc_held h pool a /\ qc_held h pool b ==>
    (qc_statement_id h a = qc_statement_id h b <=> qc_statement a = qc_statement b)
Proof simp[qc_unique_def,qc_held_def,qc_statement_id_def] >> metis_tac[DB.fetch "-" "qc_body_11"]
QED

Theorem qc_proof_exact:
  qc_unique h pool /\ qc_held h pool a /\ qc_held h pool b ==>
    (qc_proof_id h a = qc_proof_id h b <=> a = b)
Proof
  PairCases_on `a` >> PairCases_on `b` >>
  simp[qc_unique_def,qc_held_def,qc_proof_id_def,qc_proof_body_def,qc_statement_def] >>
  metis_tac[DB.fetch "-" "qc_body_11"]
QED

(* Acyclic derivations can be unfolded to finite trees. Repeated children
   are repeated in this interpretation, irrespective of physical sharing.
   Fuel bounds height only; the comparison permits different bounds. *)
Datatype:
  qc_tree = QCNode 'a (num list) (qc_tree list)
End

Definition qc_realizes_def:
  (qc_realizes tag pool 0 tree i <=> F) /\
  (qc_realizes tag pool (SUC n) (QCNode s origin children) i <=>
    ?ids. LIST_REL (qc_realizes tag pool n) children ids /\
          qc_held tag pool (s,origin,ids) /\
          qc_proof_id tag (s,origin,ids) = i)
End

Triviality qc_lists:
  !ts xs us ys.
    (!t x u y. rr t x /\ ss u y ==> (x = y <=> t = u)) /\
    LIST_REL rr ts xs /\ LIST_REL ss us ys ==>
    (xs = ys <=> ts = us)
Proof
  Induct_on `ts` >> Cases_on `xs` >> Cases_on `us` >> Cases_on `ys` >>
  simp[] >> metis_tac[]
QED

Theorem qc_tree_exact:
  qc_unique tag pool ==>
  !n t i m u j. qc_realizes tag pool n t i /\ qc_realizes tag pool m u j ==>
                (i = j <=> t = u)
Proof
  strip_tac >> Induct >- simp[qc_realizes_def] >>
  rpt gen_tac >> Cases_on `m` >- simp[qc_realizes_def] >>
  Cases_on `t` >> Cases_on `u` >> simp[qc_realizes_def] >> rpt strip_tac >>
  `ids = ids' <=> l = l'` by
   (irule qc_lists >>
    qexistsl_tac [`λt i. qc_realizes tag pool n t i`, `λt i. qc_realizes tag pool n' t i`] >>
    simp[] >> metis_tac[]) >>
  `i = j <=> (a,l0,ids) = (a',l0',ids')` by metis_tac[qc_proof_exact] >>
  fs[] >> metis_tac[]
QED

(* A consumer can inspect either citation as a first-class input and may
   select another query using the reference. The actual returned value
   accompanies the reference in the lexical reply. *)
Datatype:
  qc_mode = QCWhat | QCWhy
End

Definition qc_observe_def:
  qc_observe value tag QCWhat node =
    (value (qc_statement node),qc_statement_id tag node) /\
  qc_observe value tag QCWhy node =
    (value (qc_statement node),qc_proof_id tag node)
End

Theorem qc_observe_exact:
  qc_unique tag pool /\ qc_held tag pool a /\ qc_held tag pool b ==>
   ((qc_observe value tag QCWhat a = qc_observe value tag QCWhat b <=>
     qc_statement a = qc_statement b) /\
    (qc_observe value tag QCWhy a = qc_observe value tag QCWhy b <=> a = b))
Proof
  strip_tac >> simp[qc_observe_def] >> metis_tac[qc_statement_exact,qc_proof_exact]
QED

Definition qc_view_def:
  qc_view value tag choose graph key =
    OPTION_MAP (qc_observe value tag (choose key)) (graph key)
End

Triviality qc_at:
  qc_unique tag pool /\ IS_SOME (qc_view value tag choose old key) /\
  (!node. old key = SOME node \/ new key = SOME node ==> qc_held tag pool node) ==>
  (qc_view value tag choose new key = qc_view value tag choose old key <=>
   ?p q. old key = SOME p /\ new key = SOME q /\
         if choose key = QCWhat then qc_statement p = qc_statement q else p = q)
Proof
  Cases_on `old key` >> Cases_on `new key` >> Cases_on `choose key` >>
  simp[qc_view_def] >> rpt strip_tac >>
  metis_tac[qc_observe_exact]
QED

Theorem qc_cutoff:
  qc_unique tag pool /\ af_run client (qc_view value tag choose old) start tape stop /\
  (!key node. key IN af_reads tape /\ (old key = SOME node \/ new key = SOME node) ==>
             qc_held tag pool node) ==>
  (af_run client (qc_view value tag choose new) start tape stop <=>
   !key. key IN af_reads tape ==>
     ?p q. old key = SOME p /\ new key = SOME q /\
           if choose key = QCWhat then qc_statement p = qc_statement q else p = q)
Proof
  strip_tac >>
  `af_run client (qc_view value tag choose new) start tape stop <=>
   !q. q IN af_reads tape ==> qc_view value tag choose new q = qc_view value tag choose old q`
    by (irule af_regraft >> simp[]) >>
  pop_assum SUBST1_TAC >>
  `!key. key IN af_reads tape ==>
    (qc_view value tag choose new key = qc_view value tag choose old key <=>
     ?p q. old key = SOME p /\ new key = SOME q /\
         if choose key = QCWhat then qc_statement p = qc_statement q else p = q)`
  by (rpt strip_tac >> irule qc_at >> conj_tac
      >- metis_tac[af_read_present,IS_SOME_EXISTS] >>
      qexists_tac `pool` >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* query-statement/1 encodes these fields in a tagged canonical record.
   The source field identifies the installed source as seen by this vat. *)
Datatype:
  qc_judgment = QCJudgment num 'name 'v 'ty 'v
End

Theorem qc_statement_fields:
  qc_unique tag pool /\ qc_held tag pool (QCJudgment src key arg ty value,origin,kids) /\
  qc_held tag pool (QCJudgment src' key' arg' ty' value',origin',kids') ==>
   (qc_statement_id tag (QCJudgment src key arg ty value,origin,kids) =
    qc_statement_id tag (QCJudgment src' key' arg' ty' value',origin',kids') <=>
    src = src' /\ key = key' /\ arg = arg' /\ ty = ty' /\ value = value')
Proof
  strip_tac >>
  `qc_statement_id tag (QCJudgment src key arg ty value,origin,kids) =
   qc_statement_id tag (QCJudgment src' key' arg' ty' value',origin',kids') <=>
   qc_statement (QCJudgment src key arg ty value,origin,kids) =
   qc_statement (QCJudgment src' key' arg' ty' value',origin',kids')`
    by metis_tac[qc_statement_exact] >>
  gvs[qc_statement_def]
QED

Theorem qc_reordered_premises:
  first <> second /\ qc_unique tag pool /\
  qc_held tag pool (s,origin,[first;second;first]) /\
  qc_held tag pool (s,origin,[first;first;second]) ==>
  qc_observe valof tag QCWhat (s,origin,[first;second;first]) =
    qc_observe valof tag QCWhat (s,origin,[first;first;second]) /\
  qc_observe valof tag QCWhy (s,origin,[first;second;first]) <>
    qc_observe valof tag QCWhy (s,origin,[first;first;second])
Proof
  strip_tac >> simp[qc_observe_def,qc_statement_def,qc_statement_id_def] >>
  metis_tac[qc_proof_exact,pairTheory.PAIR_EQ,listTheory.CONS_11]
QED
