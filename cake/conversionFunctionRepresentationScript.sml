Theory conversionFunctionRepresentation
Ancestors
  conversionFunctionAdmission conversionFunctionDecode conversionFunctionCodec
  conversionFunctionPayload conversionFunctionPackageTotal conversionFunctionPackage
  conversionFunction conversionFunctionLinkSyntax list option pair combin

(* Payload conversion leaves constructors, references and lexical ordering
   intact. The images of the frame and primitive encoders may be lossy. *)
Theorem fcw_tree_representation:
  ∀t. fcw_tree I (fcm_tree action t) = fcw_tree action t
Proof Induct >> simp[fcw_tree_def,fcm_tree_def]
QED

Theorem fcw_term_representation:
  ∀t. fcw_term I (fcm_term action t) = fcw_term action t
Proof Induct >> simp[fcw_term_def,fcm_term_def,fcw_tree_representation]
QED

Theorem fcw_value_representation:
  (∀v:'a fc_value. fcw_value I (fcm_value action v) = fcw_value action v) ∧
  (∀vs:'a fc_value list. fcw_env I (fcm_env action vs) = fcw_env action vs)
Proof
  ho_match_mp_tac fc_value_induction >>
  simp[fcw_value_def,fcm_value_def,fcw_term_representation,fcw_tree_representation]
QED

Theorem fcw_package_representation:
  fcw_package I I (MAP frame pool,fcm_value action v) = fcw_package frame action (pool,v)
Proof simp[fcw_package_def,fcw_value_representation]
QED

Theorem fcw_get_encoded_package:
  fcw_get_package (fcw_package frame action (pool,v)) =
  SOME (MAP frame pool,fcm_value action v)
Proof simp[fcw_get_package_exact,fcw_package_representation]
QED

Theorem fcw_receive_encoded_package:
  fcw_receive (fcw_package frame action (pool,v)) =
  SOME (A,MAP frame pool,fcm_value action v) ⇔ fcp_well (pool,v) A
Proof
  simp[fcw_receive_exact,fcw_package_representation,GSYM fcp_well_def,fcm_well]
QED

(* Every bound gives the same option result, including an exhausted
   staging budget. Frame and primitive encoders need no injectivity. *)
Theorem fcw_encoded_application:
  fcp_well (fp,f) (FCArrow A B) ∧ fcp_well (xp,x) A ⇒
  fcw_apply_words k (fcw_package frame action (fp,f)) (fcw_package frame action (xp,x)) =
  OPTION_MAP (fcw_package frame action) (fcp_run k (fp,f) (xp,x))
Proof
  strip_tac >>
  `fcw_receive (fcw_package frame action (fp,f)) =
    SOME (FCArrow A B,MAP frame fp,fcm_value action f)` by simp[fcw_receive_encoded_package] >>
  `fcw_receive (fcw_package frame action (xp,x)) =
    SOME (A,MAP frame xp,fcm_value action x)` by simp[fcw_receive_encoded_package] >>
  simp[fcw_apply_words_def,fcm_package_run] >>
  Cases_on `fcp_run k (fp,f) (xp,x)` >> simp[] >>
  rename1 `SOME p` >> Cases_on `p` >> simp[fcw_package_representation]
QED
