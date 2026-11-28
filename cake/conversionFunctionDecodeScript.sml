Theory conversionFunctionDecode
Ancestors
  conversionFunctionDecodeSyntax conversionFunctionCodec conversionScriptRows
  conversionFunction conversionFunctionLinkSyntax list option pair arithmetic combin

(* Fuel counts nested captured closures. Every descent consumes at
   least one input word, so a full package needs no external limit. *)
Definition fcw_value_at_def:
  fcw_value_at 0 ws = NONE /\
  fcw_value_at (SUC k) ws =
    case fcw_read_node ws of
      SOME (0,[t]) => OPTION_MAP FCCode (fcw_get_tree t)
    | SOME (1,[r]) => OPTION_MAP FCAddress (fcw_get_ref r)
    | SOME (2,[a;b;e]) =>
        OPTION_BIND (fcw_get_ty a) (λA.
        OPTION_BIND (fcw_get_term b) (λbody.
        OPTION_BIND (fcw_rows e) (λrows.
          OPTION_MAP (FCClosure A body) (csw_get_list (fcw_value_at k) rows))))
    | _ => NONE
End

Definition fcw_get_value_def:
  fcw_get_value ws = fcw_value_at (LENGTH ws) ws
End

Definition fcw_get_package_def:
  fcw_get_package ws =
    case fcw_read_node ws of
      SOME (0,[frames;value]) => OPTION_MAP2 (λfs v. (fs,v))
        (fcw_rows frames) (fcw_get_value value)
    | _ => NONE
End

Triviality fcw_read_captured:
  ∀xs. (∀v. MEM v xs ⇒ get (put v) = SOME v) ⇒
       csw_get_list get (MAP put xs) = SOME xs
Proof Induct >> simp[csw_get_list_def] >> metis_tac[]
QED

Triviality fcw_captured_short:
  MEM v env ⇒
  LENGTH (fcw_value I v) < LENGTH (fcw_value I (FCClosure A b env))
Proof
  strip_tac >>
  `MEM (fcw_value I v) (fcw_env I env)` by (simp[fcw_env_map,MEM_MAP] >> metis_tac[]) >>
  `LENGTH (fcw_value I v) < LENGTH (csw_batch (fcw_env I env))`
    by metis_tac[fcw_batch_member_short] >>
  `LENGTH (csw_batch (fcw_env I env)) <
    LENGTH (fcw_value I (FCClosure A b env))`
    by (simp[fcw_value_def] >> irule fcw_node_member_short >> simp[]) >>
  decide_tac
QED

Theorem fcw_value_at_round:
  ∀k v. LENGTH (fcw_value I v) ≤ k ⇒ fcw_value_at k (fcw_value I v) = SOME v
Proof
  Induct
  >- (Cases >> simp[fcw_value_def,fcw_node_def]) >>
  Cases_on `v` >> simp[fcw_value_def,fcw_value_at_def,fcw_env_map] >>
  strip_tac >> irule fcw_read_captured >> rw[] >>
  first_x_assum irule >>
  drule fcw_captured_short >> simp[fcw_value_def,fcw_env_map] >>
  metis_tac[DECIDE ``a < b ∧ b ≤ SUC k ⇒ a ≤ k``]
QED

Theorem fcw_get_value_round[simp]:
  fcw_get_value (fcw_value I v) = SOME v
Proof simp[fcw_get_value_def,fcw_value_at_round]
QED

Theorem fcw_get_package_round[simp]:
  fcw_get_package (fcw_package I I p) = SOME p
Proof Cases_on `p` >> simp[fcw_package_def,fcw_get_package_def]
QED

Triviality fcw_read_values_sound:
  (∀w v. get w = SOME v ⇒ w = put v) ⇒
  ∀ws vs. csw_get_list get ws = SOME vs ⇒ ws = MAP put vs
Proof strip_tac >> Induct >> Cases_on `vs` >> simp[csw_get_list_def,AllCaseEqs()] >> metis_tac[]
QED

Theorem fcw_value_at_sound:
  ∀k ws v. fcw_value_at k ws = SOME v ⇒ ws = fcw_value I v
Proof
  Induct >- simp[fcw_value_at_def] >>
  rpt gen_tac >> simp[fcw_value_at_def,AllCaseEqs(),fcw_read_node_exact,
    OPTION_MAP_EQ_SOME,fcw_get_ref_exact,fcw_get_ty_exact,fcw_get_term_exact,
    fcw_get_tree_exact,fcw_rows_exact] >>
  rw[] >> gvs[fcw_read_node_exact,fcw_value_def,fcw_env_map] >> metis_tac[fcw_read_values_sound]
QED

Theorem fcw_get_value_exact:
  fcw_get_value ws = SOME v ⇔ ws = fcw_value I v
Proof metis_tac[fcw_get_value_round,fcw_value_at_sound,fcw_get_value_def]
QED

Theorem fcw_get_package_exact:
  fcw_get_package ws = SOME (pool,v) ⇔ ws = fcw_package I I (pool,v)
Proof
  simp[fcw_get_package_def,AllCaseEqs(),fcw_read_node_exact,fcw_rows_exact,
       fcw_get_value_exact,fcw_package_def] >> metis_tac[]
QED


Theorem fcw_get_package_trailing:
  extra ≠ [] ⇒ fcw_get_package (fcw_package I I p ++ extra) = NONE
Proof
  Cases_on `p` >> simp[fcw_package_def,fcw_get_package_def,fcw_read_node_trailing]
QED
