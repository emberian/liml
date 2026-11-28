Theory holeAffine
Ancestors
  residentIndexNormal requestKeyNormal replyProtocol residentConvertedReduction
  residentReduction residentCalculus residentConversion presentationAdmission
  residentChecker residentConvertedSubstitution
  list pred_set arithmetic pair sorting

(* A prefix of field programs is expressed in the remaining context. Two
   fields may mention the same hole, or either may use a computed expression.
   The unchanged outer context begins immediately after the supplied prefix. *)
Definition ha_fields_def:
  ha_fields [] = RVar /\
  ha_fields (t::ts) = rc_cons t (ha_fields ts)
End

Theorem ha_fields_lookup:
  (!ts i. i < LENGTH ts ==> ha_fields ts i = EL i ts) /\
  (!ts i. ha_fields ts (LENGTH ts + i) = RVar i)
Proof
  conj_tac >- (Induct >> simp[ha_fields_def] >> gen_tac >> Cases >> simp[]) >>
  Induct >> simp[ha_fields_def,ADD_CLAUSES] >> metis_tac[ADD_COMM]
QED

Definition ha_nf_def:
  ha_nf sigma t = ix_normal (rc_sub sigma t)
End

Definition ha_support_def:
  ha_support sigma t = SND (cv_affine (rc_sub sigma t))
End

Definition ha_agree_def:
  ha_agree kept (e:num -> num) f <=> !i. i IN kept ==> e i = f i
End

Theorem ha_nf_conversion:
  (ha_nf sigma t = ha_nf tau u) <=>
  !e. rc_eval (rc_eval e o sigma) t = rc_eval (rc_eval e o tau) u
Proof simp[ha_nf_def,ix_normal_exact,cv_index_equal_exact,rc_eval_sub]
QED

Theorem ha_stage:
  rc_sub tau (rc_sub sigma t) = rc_sub (rc_sub tau o sigma) t /\
  ha_nf tau (rc_sub sigma t) = ha_nf (rc_sub tau o sigma) t
Proof simp[ha_nf_def,rc_sub_comp]
QED

Triviality ha_zero_sum:
  !xs. SUM (MAP cv_zero xs) = 0
Proof Induct >> simp[cv_zero_def]
QED

Triviality ha_basis_sum:
  !xs i. SUM (MAP (cv_basis i) xs) = LENGTH (FILTER ($= i) xs)
Proof Induct >> simp[cv_basis_def] >> rw[] >> simp[]
QED

(* This coefficient counts repeated uses, including duplication by lets
   and multiplicities introduced by the field substitutions themselves. *)
Theorem ha_sensitivity:
  rc_eval (cv_basis i) (rc_sub sigma t) =
    rc_eval cv_zero (rc_sub sigma t) + LENGTH (FILTER ($= i) (ha_support sigma t))
Proof
  PURE_REWRITE_TAC[GSYM cv_affine_denotes,cv_value_def,ha_zero_sum,ha_basis_sum,ha_support_def] >>
  simp[]
QED

Theorem ha_sensitive_iff:
  MEM i (ha_support sigma t) <=>
  rc_eval (cv_basis i) (rc_sub sigma t) <> rc_eval cv_zero (rc_sub sigma t)
Proof
  PURE_REWRITE_TAC[ha_sensitivity] >> simp[FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]
QED

(* Exact for arbitrary sets of retained parameters, including an empty set.
   A forgotten live coordinate always has a zero/basis distinguishing pair. *)
Theorem ha_support_exact:
  (!e f. ha_agree kept e f ==> rc_eval e (rc_sub sigma t) = rc_eval f (rc_sub sigma t)) <=>
  set (ha_support sigma t) SUBSET kept
Proof
  eq_tac
  >- (rw[SUBSET_DEF] >> CCONTR_TAC >>
      `ha_agree kept (cv_basis x) cv_zero` by (rw[ha_agree_def,cv_basis_def,cv_zero_def] >> metis_tac[]) >>
      metis_tac[ha_sensitive_iff]) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  PURE_REWRITE_TAC[GSYM cv_affine_denotes,cv_value_def] >> AP_TERM_TAC >> AP_TERM_TAC >>
  irule MAP_CONG >> fs[ha_agree_def,ha_support_def,SUBSET_DEF]
QED

Theorem ha_constant:
  (!e. rc_eval e (rc_sub sigma t) = v) <=>
    ha_support sigma t = [] /\ rc_eval cv_zero (rc_sub sigma t) = v
Proof
  mp_tac (Q.INST [`kept` |-> `{}`] ha_support_exact) >> simp[ha_agree_def] >> metis_tac[]
QED

(* The compact certificate used by the translated request checker is also
   complete for comparing two typed residuals under a common parameter count. *)
Theorem ha_compact_key:
  cv_synth J G (rc_sub sigma t) RNat /\ cv_synth J G (rc_sub tau u) RNat ==>
  ((rq_key_nf (LENGTH G) (rc_sub sigma t) = rq_key_nf (LENGTH G) (rc_sub tau u)) <=>
    ha_nf sigma t = ha_nf tau u)
Proof simp[ha_nf_def,ix_normal_exact] >> metis_tac[rq_key_nf_complete]
QED

(* This pass retains demand from dead let bindings, computed annotations
   and evidence-bearing field programs. Bound variables themselves refer to
   the new let binder and insert no field program. *)
Definition ha_reqs_def:
  ha_reqs need (RVar i) = need i /\
  ha_reqs need (RLit n) = [] /\
  ha_reqs need (RKnown r k v) = [(r,k,v)] /\
  ha_reqs need (RAdd a b) = ha_reqs need a ++ ha_reqs need b /\
  ha_reqs need (RLet a b) = ha_reqs need a ++ ha_reqs (rc_cons [] need) b /\
  ha_reqs need (RSeal r k p) = ha_reqs need r ++ ha_reqs need k ++ ha_reqs need p
End

Triviality ha_lift_needs:
  rc_facts o rc_lift sigma = rc_cons [] (rc_facts o sigma)
Proof simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem ha_reqs_exact:
  !t sigma. rc_facts (rc_sub sigma t) = ha_reqs (rc_facts o sigma) t
Proof Induct >> simp[ha_reqs_def,ha_lift_needs]
QED

Theorem ha_admit:
  cv_accept (rc_admits old) G (rc_sub sigma t) A ==>
  (cv_accept (rc_admits cut) G (rc_sub sigma t) A <=>
    set (ha_reqs (rc_facts o sigma) t) SUBSET set cut)
Proof metis_tac[ha_reqs_exact,cv_accept_recheck,pa_supported_list]
QED

Theorem ha_guard_true:
  (!e. rc_eval e (rc_sub sigma a) = rc_eval e (rc_sub sigma b)) <=>
    ha_nf sigma a = ha_nf sigma b
Proof simp[ha_nf_def,ix_normal_exact,cv_index_equal_exact]
QED

(* Even a folded true guard must check both manifests before entering p. *)
Theorem ha_live_true:
  ha_nf sigma a = ha_nf sigma b ==>
  (rp_live (rc_admits cut) (RPIf (rc_sub sigma a) (rc_sub sigma b) p q) vs =
    if set (ha_reqs (rc_facts o sigma) a ++ ha_reqs (rc_facts o sigma) b) SUBSET set cut
    then rp_live (rc_admits cut) p vs else NONE)
Proof simp[GSYM ha_guard_true,rp_live_def,pa_supported_list,ha_reqs_exact,UNION_SUBSET]
QED

(* A Ground check observes one address/value triple in the current cut.
   Looking across all finite cuts allows equality of these observations to
   separate any changed address or payload by a singleton cut. *)
Definition ha_triple_def:
  ha_triple sigma r k p e =
    (rc_eval e (rc_sub sigma r),rc_eval e (rc_sub sigma k),rc_eval e (rc_sub sigma p))
End

Theorem ha_ground_finite_cut:
  rc_sem_type (rc_admits cut) e (rc_tsub sigma (RGround r k)) (rc_eval e (rc_sub sigma p)) <=>
    MEM (ha_triple sigma r k p e) cut
Proof simp[ha_triple_def,rc_admits_def]
QED

Triviality ha_triple_separates:
  (!cut. MEM x cut <=> MEM y cut) <=> x = y
Proof eq_tac >> rw[] >> first_x_assum (qspec_then `[x]` mp_tac) >> simp[]
QED

Theorem ha_address_support:
  (!e f. ha_agree kept e f ==> !cut.
      (rc_sem_type (rc_admits cut) e (rc_tsub sigma (RGround r k)) (rc_eval e (rc_sub sigma p)) <=>
       rc_sem_type (rc_admits cut) f (rc_tsub sigma (RGround r k)) (rc_eval f (rc_sub sigma p)))) <=>
    set (ha_support sigma r ++ ha_support sigma k ++ ha_support sigma p) SUBSET kept
Proof
  PURE_REWRITE_TAC[ha_ground_finite_cut,ha_triple_separates,ha_triple_def,PAIR_EQ,
                   LIST_TO_SET_APPEND,UNION_SUBSET,GSYM ha_support_exact] >>
  metis_tac[]
QED

(* A previously checked residual can be used again exactly when the
   telescope, declared address and source program are still admitted.
   ha_reqs looks through the substituted source before numeric normalization. *)
Theorem ha_typed_projection:
  cv_decide old G (rc_sub sigma t) (rc_tsub sigma (RGround r k)) ==>
  (cv_decide cut G (rc_sub sigma t) (rc_tsub sigma (RGround r k)) <=>
     EVERY (cv_supported_type (rc_admits cut)) G /\
     set (ha_reqs (rc_facts o sigma) r ++ ha_reqs (rc_facts o sigma) k ++
          ha_reqs (rc_facts o sigma) t) SUBSET set cut)
Proof
  strip_tac >> drule cv_cut_recheck >>
  simp[pa_supported_list,ha_reqs_exact,UNION_SUBSET] >> metis_tac[]
QED

Theorem ha_dead_receipt:
  ha_nf (ha_fields [RKnown root key value]) (RLet (RVar 0) (RLit n)) =
    ha_nf (ha_fields [RLit value]) (RLet (RVar 0) (RLit n)) /\
  ha_reqs (rc_facts o ha_fields [RKnown root key value]) (RLet (RVar 0) (RLit n)) =
    [(root,key,value)] /\
  ha_reqs (rc_facts o ha_fields [RLit value]) (RLet (RVar 0) (RLit n)) = []
Proof simp[ha_nf_def,ix_normal_def,cv_affine_def,cv_poly_def,ha_reqs_def,ha_fields_def]
QED
