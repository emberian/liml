Theory commonWitnessInterpretation
Ancestors commonWitnessOptionMap commonWitness numposrep list rich_list arithmetic pair

(* Each Candle word inhabits an arbitrary type S. The kernel universally
   quantifies the terminal word and the two unary word constructors.
   n2l has least significant digit first, whereas the profile emits the
   most significant digit first and builds the expression with itlist. *)
Definition cwi_word_def:
  cwi_word (seed:'a) bitzero bitone n =
    FOLDR (λdigit tail. if digit = 0 then bitzero tail else bitone tail) seed (REVERSE (n2l 2 n))
End
Definition cwi_rule_def:
  cwi_rule read (P:'s->'e->'a->bool) view event (offers:num list) (w:'a) <=>
    (EVERY (P view event) (MAP read offers) ==> P view event w)
End
Definition cwi_sequent_def:
  cwi_sequent read view name (rows:(num # num list) list) w <=>
    !P. EVERY (λrow. MEM w (MAP read (SND row)) /\ cwi_rule read P view (name (FST row)) (SND row) w) rows
End
Theorem cwi_membership:
  cwi_sequent read view name rows w <=>
    !e opts. MEM (e,opts) rows ==> MEM w (MAP read opts)
Proof simp[cwi_sequent_def,cwi_rule_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED
Triviality cwi_cons:
  cwi_sequent read view name ((e,opts)::rows) w <=>
    MEM w (MAP read opts) /\ cwi_sequent read view name rows w
Proof simp[cwi_membership] >> metis_tac[]
QED
Theorem cwi_literal:
  cwi_sequent I view name rows w <=> common_value rows w
Proof simp[cwi_membership,common_value_exact,MAP_ID]
QED
Theorem cwi_positions:
  cwm_valid xs ys f /\ i < LENGTH xs ==>
    EL i f < LENGTH ys /\ EL (EL i f) (MAP read ys) = EL i (MAP read xs)
Proof simp[cwm_valid_def,EL_MAP]
QED
Theorem cwi_vector_check:
  cwm_valid xs ys js <=>
  LIST_REL (λx j. j < LENGTH ys /\ EL j ys = x) xs js
Proof simp[cwm_valid_def,LIST_REL_EL_EQN,EQ_SYM_EQ]
QED
Theorem cwi_duplicate_positions:
  cwm_valid [7;7] [2;7;7] [2;1] /\ cwm_valid [7;7] [2;7;7] [1;1] /\
  EL 0 [2n;1] <> EL 0 [1n;1]
Proof rewrite_tac[cwi_vector_check] >> EVAL_TAC
QED
Theorem cwi_offers:
  cwm_valid xs ys f ==> !v. MEM v (MAP read xs) ==> MEM v (MAP read ys)
Proof simp[MEM_MAP] >> metis_tac[cwm_member]
QED
(* Specialize Q to ignore the complete old scope and old event. The new
   premises are enough exactly because every source occurrence has a
   receiving occurrence of the same value. *)
Theorem cwi_scoped_rule:
  cwm_valid xs ys f /\ (!Q. cwi_rule read Q old_scope old_event xs w) ==>
  cwi_rule read P new_scope new_event ys w
Proof
  simp[cwi_rule_def,EVERY_MEM] >> rpt strip_tac >>
  qpat_x_assum `!Q. _` (qspec_then `λs e v. P new_scope new_event v` mp_tac) >>
  simp[] >> metis_tac[cwi_offers]
QED
Theorem cwi_row_transport:
  cwm_valid xs ys f /\ cwi_sequent read old_scope old_name [(old_event,xs)] w ==>
  cwi_sequent read new_scope new_name [(new_event,ys)] w
Proof simp[cwi_membership] >> metis_tac[cwi_offers]
QED

(* For abstract candidates inside a fixed interpretation the global
   witness support is an intersection. This law holds independently of
   whether individual source rows embed in individual receiving rows. *)
Theorem cwi_intersection:
  (!w. cwi_sequent read old_scope old_name src w ==> cwi_sequent read dst_scope dst_name dst w) <=>
  !e opts w. MEM (e,opts) dst /\ (!d xs. MEM (d,xs) src ==> MEM w (MAP read xs)) ==>
    MEM w (MAP read opts)
Proof simp[cwi_membership] >> metis_tac[]
QED
Theorem cwi_numeric_intersection:
  (!w. common_value [(11,[7;4]);(12,[7;5])] w ==> common_value [(40,[7])] w) /\
  ~(?i f. i < 2 /\ cwm_valid (EL i [[7;4];[7;5]]) [7] f)
Proof
  conj_tac >- (simp[common_value_def] >> metis_tac[DECIDE ``4n <> 5``]) >>
  strip_tac >> `i = 0 \/ i = 1` by decide_tac >>
  gvs[] >> drule cwm_member >> disch_then (fn th =>
    mp_tac (Q.SPEC `4` th) >> mp_tac (Q.SPEC `5` th)) >> simp[]
QED

(* The free numeric interpretation distinguishes 4, 5, and 7. A Boolean
   word algebra with constant-zero bit0 and identity bit1 identifies 4
   and 5 while preserving a distinct 7. This refutes the pointwise
   inference for an abstract witness at all interpretations. The fixed
   literal 7 retains a uniform positional proof. *)
Definition cwi_bool_def:
  cwi_bool = cwi_word T (λx. F) I
End
Theorem cwi_bool_codes:
  cwi_bool 4 = F /\ cwi_bool 5 = F /\ cwi_bool 7 = T
Proof EVAL_TAC
QED
Theorem cwi_intersection_countermodel:
  cwi_sequent cwi_bool os oname [(11,[7;4]);(12,[7;5])] F /\
  ~cwi_sequent cwi_bool ns nname [(40,[7])] F /\
  !read:num -> 'a. cwi_sequent read ns nname [(40,[7])] (read 7)
Proof simp[cwi_cons,cwi_sequent_def,cwi_bool_codes]
QED
