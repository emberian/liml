Theory fiberQuantifierConstraints
Ancestors fiberQuantifierSummary fiberQuantifierEvidence list pair numpair arithmetic

(* Ordinary Boolean CNF. The sign is T on a positive literal. *)
Definition fql_literal_def:
  fql_literal (value:num -> bool) (positive,x) = (value x = positive)
End
Definition fql_sat_def:
  fql_sat clauses value <=> EVERY (EXISTS (fql_literal value)) clauses
End
Definition fql_key_def:
  fql_key (positive,x) = npair x (if positive then 0 else 1)
End
Definition fql_pair_def:
  fql_pair x =
   [FQGClaim T [npair x 0;npair x 1] T;
    FQGClaim F [npair x 0;npair x 1] F]
End
Definition fql_claim_def:
  fql_claim c = FQGClaim T (MAP fql_key c) T
End
Definition fql_compile_def:
  fql_compile clauses =
    FLAT (MAP (λlit. fql_pair (SND lit)) (FLAT clauses)) ++ MAP fql_claim clauses
End
Definition fql_encode_def:
  fql_encode v k = if nsnd k = 0 then v (nfst k) else ~v (nfst k)
End
Definition fql_decode_def:
  fql_decode v x = v (npair x 0)
End
Theorem fql_retract:
  fql_decode (fql_encode v) = v
Proof simp[fql_decode_def,fql_encode_def,FUN_EQ_THM]
QED
Triviality fql_pair_exact:
  EVERY (fqg_true v) (fql_pair x) <=> v (npair x 1) = ~v (npair x 0)
Proof
  Cases_on `v (npair x 1)` >> Cases_on `v (npair x 0)` >>
  simp[fql_pair_def,fqg_true_def,fqev_eval_def]
QED
Triviality fql_clause_exact:
  fqg_true v (fql_claim c) <=> ?lit. MEM lit c /\ v (fql_key lit)
Proof simp[fql_claim_def,fqg_true_def,fqev_eval_def,EXISTS_MEM,MEM_MAP] >> metis_tac[]
QED
Theorem fql_encoded_lit:
  !lit. fql_encode v (fql_key lit) = fql_literal v lit
Proof PairCases >> Cases_on `lit0` >> simp[fql_encode_def,fql_key_def,fql_literal_def]
QED
Triviality fql_decoded_lit:
  !lit. v (npair (SND lit) 1) = ~v (npair (SND lit) 0) ==>
    (v (fql_key lit) <=> fql_literal (fql_decode v) lit)
Proof PairCases >> Cases_on `lit0` >> simp[fql_decode_def,fql_key_def,fql_literal_def]
QED
Theorem fql_compiled:
  fqg_ok (fql_compile clauses) (K NONE) v <=>
  (!lit. MEM lit (FLAT clauses) ==> v (npair (SND lit) 1) = ~v (npair (SND lit) 0)) /\
  (!c. MEM c clauses ==> ?lit. MEM lit c /\ v (fql_key lit))
Proof
  pure_rewrite_tac[fqg_ok_def,fql_compile_def,EVERY_APPEND,EVERY_FLAT,EVERY_MAP] >> BETA_TAC >>
  simp[fqev_extends_def,fql_pair_exact,fql_clause_exact,EVERY_MEM,MEM_FLAT] >> metis_tac[]
QED
Theorem fql_encode_model:
  fql_sat clauses v ==> fqg_ok (fql_compile clauses) (K NONE) (fql_encode v)
Proof
  pure_rewrite_tac[fql_compiled,fql_sat_def,EVERY_MEM,EXISTS_MEM,fql_encoded_lit] >> simp[fql_encode_def]
QED
Theorem fql_decode_model:
  fqg_ok (fql_compile clauses) (K NONE) v ==> fql_sat clauses (fql_decode v)
Proof
  simp[fql_compiled,fql_sat_def,EVERY_MEM,EXISTS_MEM] >> rpt strip_tac >>
  metis_tac[fql_decoded_lit,MEM_FLAT]
QED
Theorem fql_conflict:
  fqg_decide mode new (fql_compile clauses) (K NONE) = FQGConflict <=> ~?v. fql_sat clauses v
Proof simp[fqg_classification] >> metis_tac[fql_encode_model,fql_decode_model]
QED
(* Ask whether every satisfying assignment gives a particular variable b.
   Both directions pass actual assignments along the encoding maps. *)
Theorem fql_entails:
  fqg_decide T [npair x 0] (fql_compile clauses) (K NONE) = FQGFixed b <=>
  (?v. fql_sat clauses v) /\ !v. fql_sat clauses v ==> v x = b
Proof
  simp[fqg_classification,fqev_eval_def] >> eq_tac >> rpt strip_tac
  >> metis_tac[fql_encode_model,fql_decode_model,fql_decode_def,fql_retract]
QED
Triviality fql_pair_length[simp]: LENGTH (fql_pair x) = 2
Proof simp[fql_pair_def]
QED
Triviality fql_pair_cost:
  !l. LENGTH (FLAT (MAP (λlit. fql_pair (SND lit)) l)) = 2 * LENGTH l
Proof Induct >> simp[arithmeticTheory.MULT_CLAUSES]
QED
Theorem fql_size:
  LENGTH (fql_compile clauses) = 2 * LENGTH (FLAT clauses) + LENGTH clauses
Proof simp[fql_compile_def,fql_pair_cost]
QED

(* Compile a received ledger in the other direction. A possible witness gives
   one disjunctive clause; a neutral assertion gives unit clauses for all
   members. Only the finite support of these constraints needs to be pinned. *)
Definition fql_members_def:
  fql_members (FQGClaim a xs b) = xs
End
Definition fql_rows_def:
  fql_rows (FQGClaim a xs b) =
    if a = b then [MAP (λx. (a,x)) xs] else MAP (λx. [(~a,x)]) xs
End
Theorem fql_rows_correct:
  fql_sat (fql_rows c) v <=> fqg_true v c
Proof
  Cases_on `c` >> Cases_on `b` >> Cases_on `b0` >>
  simp[fql_rows_def,fql_sat_def,fql_literal_def,EVERY_MAP,EXISTS_MAP,
       fqg_true_def,fqev_boolean_quantifiers,EVERY_MEM,EXISTS_MEM,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED
Definition fql_keys_def:
  fql_keys claims = FLAT (MAP fql_members claims)
End
Definition fql_pins_def:
  fql_pins [] (p:num -> bool option) = [] /\
  fql_pins (x::xs) p = case p x of
    NONE => fql_pins xs p | SOME b => [(b,x)] :: fql_pins xs p
End
Triviality fql_sat_nil[simp]: fql_sat [] v
Proof simp[fql_sat_def]
QED
Triviality fql_unit[simp]:
  fql_sat ([(b,x)] :: clauses) v <=> (v x = b) /\ fql_sat clauses v
Proof simp[fql_sat_def,fql_literal_def]
QED
Theorem fql_pins_correct:
  !xs. fql_sat (fql_pins xs p) v <=> !x b. MEM x xs /\ p x = SOME b ==> v x = b
Proof
  Induct >> simp[fql_pins_def] >> gen_tac >> Cases_on `p h` >>
  gvs[RIGHT_AND_OVER_OR,DISJ_IMP_THM,FORALL_AND_THM]
QED
Definition fql_solver_def:
  fql_solver claims p = FLAT (MAP fql_rows claims) ++ fql_pins (fql_keys claims) p
End
Theorem fql_constraints:
  fql_sat (fql_solver claims p) v <=>
  EVERY (fqg_true v) claims /\
  (!x b. MEM x (fql_keys claims) /\ p x = SOME b ==> v x = b)
Proof
  `!xs ys. fql_sat (xs ++ ys) v <=> fql_sat xs v /\ fql_sat ys v` by simp[fql_sat_def] >>
  `!cs. fql_sat (FLAT (MAP fql_rows cs)) v <=> EVERY (fqg_true v) cs` by
    (Induct >> simp[fql_rows_correct]) >>
  simp[fql_solver_def,fql_pins_correct]
QED
Definition fql_finish_def:
  fql_finish claims p v x =
    if MEM x (fql_keys claims) then v x else fqev_fill F p x
End
Triviality fql_agree:
  (!x. MEM x (fql_members c) ==> u x = v x) ==> (fqg_true u c <=> fqg_true v c)
Proof
  Cases_on `c` >> simp[fql_members_def,fqg_true_def,fqev_eval_def,EXISTS_MEM] >>
  strip_tac >>
  `(?x. MEM x l /\ u x = b) <=> (?x. MEM x l /\ v x = b)` by metis_tac[] >> simp[]
QED
Theorem fql_restore:
  fql_sat (fql_solver claims p) v ==> fqg_ok claims p (fql_finish claims p v)
Proof
  rw[fql_constraints,fqg_ok_def]
  >- (simp[fqev_extends_def,fql_finish_def] >> rpt strip_tac >>
      Cases_on `MEM x (fql_keys claims)` >> simp[] >> metis_tac[fqev_fill_extends,fqev_extends_def]) >>
  fs[EVERY_MEM] >> rpt strip_tac >>
  qsuff_tac `fqg_true (fql_finish claims p v) e <=> fqg_true v e` >- metis_tac[] >>
  irule fql_agree >> simp[fql_finish_def,fql_keys_def,MEM_FLAT,MEM_MAP] >> metis_tac[]
QED
Theorem fql_forget:
  fqg_ok claims p v ==> fql_sat (fql_solver claims p) v
Proof simp[fql_constraints,fqg_ok_def,fqev_extends_def]
QED
Theorem fql_solvable:
  (?v. fql_sat (fql_solver claims p) v) <=> ?u. fqg_ok claims p u
Proof metis_tac[fql_restore,fql_forget]
QED
(* Truth is possible exactly when adding that summary gives a satisfiable
   instance. Two calls distinguish inconsistent, fixed, and open ledgers. *)
Theorem fql_possible:
  IS_SOME (fqg_find a xs claims p b) <=>
  ?v. fql_sat (fql_solver (FQGClaim a xs b::claims) p) v
Proof simp[fqg_find_exact,fql_solvable,fqg_ok_def,fqg_true_def] >> metis_tac[]
QED

(* Count literal occurrences, including duplicates. No witness expansion or
   products of alternatives occur when constructing the solver instance. *)
Triviality fql_unit_count:
  !xs. LENGTH (FLAT (MAP (λx. [(b:bool,x:num)]) xs)) = LENGTH xs
Proof Induct >> simp[]
QED
Triviality fql_row_count:
  LENGTH (FLAT (fql_rows c)) = LENGTH (fql_members c) /\
  LENGTH (fql_rows c) <= 1 + LENGTH (fql_members c)
Proof Cases_on `c` >> rw[fql_rows_def,fql_members_def,fql_unit_count] >> simp[]
QED
Triviality fql_support_count:
  !cs. LENGTH (FLAT (FLAT (MAP fql_rows cs))) = LENGTH (fql_keys cs) /\
       LENGTH (FLAT (MAP fql_rows cs)) <= LENGTH cs + LENGTH (fql_keys cs)
Proof
  Induct >> simp[fql_keys_def,FLAT_APPEND,fql_row_count] >>
  gen_tac >> mp_tac (Q.INST [`c` |-> `h`] fql_row_count) >>
  fs[fql_keys_def] >> decide_tac
QED
Triviality fql_pin_count:
  !xs. LENGTH (FLAT (fql_pins xs p)) <= LENGTH xs /\
       LENGTH (fql_pins xs p) <= LENGTH xs
Proof
  Induct >> simp[fql_pins_def] >> gen_tac >> Cases_on `p h` >> simp[] >> decide_tac
QED
Theorem fql_solver_size:
  LENGTH (FLAT (fql_solver claims p)) <= 2 * LENGTH (fql_keys claims) /\
  LENGTH (fql_solver claims p) <= LENGTH claims + 2 * LENGTH (fql_keys claims)
Proof
  simp[fql_solver_def,FLAT_APPEND] >>
  mp_tac (Q.SPEC `claims` fql_support_count) >>
  mp_tac (Q.SPEC `fql_keys claims` fql_pin_count) >> decide_tac
QED

