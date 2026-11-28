Theory dependentFrameKey
Ancestors
  requestKeyNormal residentConversion residentCalculus list arithmetic

(* The wire order puts the intercept first and then visits coordinates in
   ascending de Bruijn index. A suspended prefix never evaluates a later
   coordinate. This is an ordering of the same observations as rq_key_nf. *)
Definition df_values_def:
  df_values off 0 t = [] /\
  df_values off (SUC n) t =
    rc_eval (cv_basis off) t :: df_values (SUC off) n t
End

Definition df_prefix_def:
  df_prefix 0 t = [] /\
  df_prefix (SUC n) t = rc_eval cv_zero t :: df_values 0 n t
End

Definition df_cut_def:
  df_cut k witness (vs:num list) l r <=>
    0 < k /\ k <= SUC (LENGTH vs) /\
    witness = df_prefix k l /\ witness = df_prefix k r
End

Definition df_range_eq_def:
  df_range_eq off 0 l r = T /\
  df_range_eq off (SUC n) l r =
    (rc_eval (cv_basis off) l = rc_eval (cv_basis off) r /\
     df_range_eq (SUC off) n l r)
End

Definition df_suffix_def:
  df_suffix 0 (vs:num list) l r =
    (rc_eval cv_zero l = rc_eval cv_zero r /\ df_range_eq 0 (LENGTH vs) l r) /\
  df_suffix (SUC n) vs l r = df_range_eq n (LENGTH vs - n) l r
End

Theorem df_values_length:
  !n off t. LENGTH (df_values off n t) = n
Proof Induct >> simp[df_values_def]
QED

Theorem df_prefix_length:
  LENGTH (df_prefix k t) = k
Proof Cases_on `k` >> simp[df_prefix_def,df_values_length]
QED

Theorem df_values_append:
  !m off n t. df_values off (m + n) t =
    df_values off m t ++ df_values (off + m) n t
Proof Induct >> simp[df_values_def,ADD_CLAUSES]
QED

Theorem df_prefix_extend:
  df_prefix (SUC (m + n)) t = df_prefix (SUC m) t ++ df_values m n t
Proof simp[df_prefix_def,df_values_append]
QED

Theorem df_range_eq_values:
  !n off l r. df_range_eq off n l r <=> df_values off n l = df_values off n r
Proof Induct >> simp[df_range_eq_def,df_values_def]
QED

Theorem df_range_eq_append:
  df_range_eq off (m + n) l r <=>
    df_range_eq off m l r /\ df_range_eq (off + m) n l r
Proof simp[df_range_eq_values,df_values_append,APPEND_11_LENGTH,df_values_length]
QED

Theorem df_range_eq_exact:
  !n off l r. df_range_eq off n l r <=>
    !i. off <= i /\ i < off + n ==> rc_eval (cv_basis i) l = rc_eval (cv_basis i) r
Proof
  Induct >> simp[df_range_eq_def,ADD_CLAUSES] >>
  rpt gen_tac >>
  CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV
    [DECIDE ``off <= i /\ i < SUC (n + off) <=>
               i = off \/ SUC off <= i /\ i < SUC (n + off)``])) >>
  simp[DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem df_full_prefix:
  df_prefix (SUC n) l = df_prefix (SUC n) r <=> rq_key_nf n l = rq_key_nf n r
Proof simp[df_prefix_def,rq_key_nf_def,rq_coords_exact,GSYM df_range_eq_values,df_range_eq_exact]
QED

(* Accepting the suffix from an authenticated suspension checks precisely the
   full open key and the saved witness. An invented prefix cannot be repaired
   by spending more comparison fuel. *)
Theorem df_cut_suffix_iff:
  df_cut k witness vs l r /\ df_suffix k vs l r <=>
    0 < k /\ k <= SUC (LENGTH vs) /\ witness = df_prefix k l /\
    rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r
Proof
  Cases_on `k` >> simp[df_cut_def,df_suffix_def] >>
  Cases_on `n <= LENGTH vs` >> simp[] >>
  `LENGTH vs = n + (LENGTH vs - n)` by decide_tac >>
  simp[GSYM df_full_prefix] >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[df_prefix_extend,APPEND_11_LENGTH,df_prefix_length,GSYM df_range_eq_values] >>
  metis_tac[]
QED

(* A verifier can keep the old, authenticated witness and check just the next
   range. Concatenating the new values yields precisely the later cut. *)
Theorem df_cut_extend:
  df_cut (SUC m) w vs l r /\ m + n <= LENGTH vs ==>
  (df_cut (SUC (m + n)) (w ++ df_values m n l) vs l r <=> df_range_eq m n l r)
Proof
  simp[df_cut_def,df_prefix_extend,df_range_eq_values] >> strip_tac >> gvs[]
QED

Theorem df_suffix_split:
  m + n <= LENGTH vs ==>
  (df_suffix (SUC m) vs l r <=> df_range_eq m n l r /\ df_suffix (SUC (m + n)) vs l r)
Proof
  strip_tac >> simp[df_suffix_def] >>
  `LENGTH vs - m = n + (LENGTH vs - (m + n))` by decide_tac >>
  pop_assum SUBST1_TAC >> simp[df_range_eq_append]
QED
