Theory conversionFunctionCodec
Ancestors
  conversionFunction conversionFunctionLinkSyntax conversionScriptRows list
  option pair arithmetic combin

(* Each constructor tag is followed by one counted batch. Even scalar
   fields occupy a row, so arbitrary payload words need no escaping. *)
Definition fcw_node_def:
  fcw_node (tag:num) fields = tag :: csw_batch fields
End

Definition fcw_rows_def:
  fcw_rows ws = case csw_get_batch ws of
    SOME (fields,[]) => SOME fields | _ => NONE
End

Definition fcw_read_node_def:
  fcw_read_node [] = NONE /\
  fcw_read_node (tag::ws) = OPTION_MAP (λfields. (tag,fields)) (fcw_rows ws)
End

Theorem fcw_rows_exact:
  fcw_rows ws = SOME fields ⇔ ws = csw_batch fields
Proof simp[fcw_rows_def,AllCaseEqs(),csw_get_batch_exact]
QED

Theorem fcw_read_node_exact:
  fcw_read_node ws = SOME (tag,fields) ⇔ ws = fcw_node tag fields
Proof
  Cases_on `ws` >> simp[fcw_read_node_def,fcw_node_def,OPTION_MAP_EQ_SOME,fcw_rows_exact] >>
  metis_tac[]
QED

Theorem fcw_rows_round[simp]:
  fcw_rows (csw_batch fields) = SOME fields
Proof simp[fcw_rows_exact]
QED

Theorem fcw_read_node_round[simp]:
  fcw_read_node (fcw_node tag fields) = SOME (tag,fields)
Proof simp[fcw_read_node_exact]
QED

Theorem fcw_batch_eq[simp]:
  csw_batch xs = csw_batch ys ⇔ xs = ys
Proof metis_tac[fcw_rows_round,optionTheory.SOME_11]
QED

Theorem fcw_node_eq[simp]:
  fcw_node t fs = fcw_node u gs ⇔ t = u ∧ fs = gs
Proof simp[fcw_node_def]
QED

Definition fcw_ty_def:
  fcw_ty FCScriptTy = fcw_node 0 [] /\
  fcw_ty FCAddrTy = fcw_node 1 [] /\
  fcw_ty (FCArrow A B) = fcw_node 2 [fcw_ty A; fcw_ty B]
End

Definition fcw_ref_def:
  fcw_ref (CFRel ph) = fcw_node 0 [[cfl_index ph]] /\
  fcw_ref (CFCap i) = fcw_node 1 [[i]]
End

Definition fcw_tree_def:
  fcw_tree put CFStop = fcw_node 0 [] /\
  fcw_tree put (CFNext r op k) = fcw_node 1 [fcw_ref r; put op; fcw_tree put k] /\
  fcw_tree put (CFCase r i n t e) =
    fcw_node 2 [fcw_ref r; [i]; [n]; fcw_tree put t; fcw_tree put e]
End

Definition fcw_term_def:
  fcw_term put (FCVar i) = fcw_node 0 [[i]] /\
  fcw_term put (FCLam A b) = fcw_node 1 [fcw_ty A; fcw_term put b] /\
  fcw_term put (FCApp f x) = fcw_node 2 [fcw_term put f; fcw_term put x] /\
  fcw_term put (FCScript t) = fcw_node 3 [fcw_tree put t] /\
  fcw_term put (FCAddr r) = fcw_node 4 [fcw_ref r] /\
  fcw_term put (FCDo a op) = fcw_node 5 [fcw_term put a; put op] /\
  fcw_term put (FCSeq p q) = fcw_node 6 [fcw_term put p; fcw_term put q] /\
  fcw_term put (FCIf a i n p q) =
    fcw_node 7 [fcw_term put a; [i]; [n]; fcw_term put p; fcw_term put q]
End

Definition fcw_value_def:
  fcw_value put (FCCode t) = fcw_node 0 [fcw_tree put t] /\
  fcw_value put (FCAddress r) = fcw_node 1 [fcw_ref r] /\
  fcw_value put (FCClosure A b env) =
    fcw_node 2 [fcw_ty A; fcw_term put b; csw_batch (fcw_env put env)] /\
  fcw_env put [] = [] /\
  fcw_env put (v::vs) = fcw_value put v :: fcw_env put vs
End

Definition fcw_package_def:
  fcw_package frame action (pool,v) =
    fcw_node 0 [csw_batch (MAP frame pool); fcw_value action v]
End

Theorem fcw_env_map:
  ∀vs. fcw_env put vs = MAP (fcw_value put) vs
Proof Induct >> simp[fcw_value_def]
QED

Theorem fcw_ty_eq[simp]:
  ∀a b. fcw_ty a = fcw_ty b ⇔ a = b
Proof Induct >> Cases_on `b` >> simp[fcw_ty_def]
QED

Theorem fcw_ref_eq[simp]:
  fcw_ref r = fcw_ref s ⇔ r = s
Proof
  Cases_on `r` >> Cases_on `s` >> simp[fcw_ref_def] >>
  metis_tac[cfl_phase_index]
QED

Theorem fcw_tree_eq:
  (∀a b. put a = put b ⇔ a = b) ⇒
  ∀p q. fcw_tree put p = fcw_tree put q ⇔ p = q
Proof strip_tac >> Induct >> Cases_on `q` >> simp[fcw_tree_def]
QED

Theorem fcw_term_eq:
  (∀a b. put a = put b ⇔ a = b) ⇒
  ∀p q. fcw_term put p = fcw_term put q ⇔ p = q
Proof strip_tac >> Induct >> Cases_on `q` >> simp[fcw_term_def,fcw_tree_eq]
QED

Theorem fcw_value_env_eq:
  (∀a b. put a = put b ⇔ a = b) ⇒
  (∀v w. fcw_value put v = fcw_value put w ⇔ v = w) ∧
  (∀vs ws. fcw_env put vs = fcw_env put ws ⇔ vs = ws)
Proof
  strip_tac >> ho_match_mp_tac (TypeBase.induction_of “:'a fc_value”) >>
  rpt conj_tac >> rpt gen_tac >> rpt disch_tac >>
  TRY (Cases_on `w`) >> TRY (Cases_on `ws`) >>
  simp[fcw_value_def,fcw_tree_eq,fcw_term_eq]
QED

Theorem fcw_package_eq:
  (∀a b. frame a = frame b ⇔ a = b) ∧
  (∀a b. action a = action b ⇔ a = b) ⇒
  (fcw_package frame action x = fcw_package frame action y ⇔ x = y)
Proof
  Cases_on `x` >> Cases_on `y` >> rw[fcw_package_def] >>
  imp_res_tac fcw_value_env_eq >> simp[] >>
  qsuff_tac `∀xs ys. MAP frame xs = MAP frame ys ⇔ xs = ys` >- simp[] >>
  Induct >> Cases_on `ys` >> simp[]
QED

Theorem fcw_package_words_eq[simp]:
  fcw_package I I x = fcw_package I I y ⇔ x = y
Proof irule fcw_package_eq >> simp[]
QED

(* Each inner parser can recurse within the length of the enclosing
   payload, including when captured values themselves hold environments. *)
Theorem fcw_batch_member_short:
  ∀fields x. MEM x fields ⇒ LENGTH x < LENGTH (csw_batch fields)
Proof
  Induct >> simp[csw_batch_def,csw_block_def] >> rw[] >>
  res_tac >> fs[csw_batch_def,csw_block_def]
QED

Theorem fcw_node_member_short:
  MEM x fields ⇒ LENGTH x < LENGTH (fcw_node tag fields)
Proof strip_tac >> drule fcw_batch_member_short >> simp[fcw_node_def] >> decide_tac
QED

(* Shared with the front end: the environment captures pool slot zero,
   and the closure body contains two distinct de Bruijn indices. *)
Theorem fcw_closure_fixture:
  fcw_package I I ([[7;19]],
    FCClosure (FCArrow FCAddrTy FCScriptTy)
      (FCApp (FCVar 0) (FCVar 1)) [FCAddress (CFCap 0)]) =
    [0;2;4;1;2;7;19;34;2;3;8;2;2;2;1;0;2;0;0;12;2;2;4;0;1;1;0;
     4;0;1;1;1;9;1;7;1;1;4;1;1;1;0]
Proof EVAL_TAC
QED
