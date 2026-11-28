Theory conversionFunctionDecodeSyntax
Ancestors
  conversionFunctionCodec conversionFunctionLinkSyntax conversionFunction conversionScriptRows
  arithmetic list option pair combin

(* A node contains one length-delimited field for each constructor
   argument. The reader consumes the whole node and rejects extra fields. *)
Theorem fcw_read_node_trailing:
  extra <> [] ==> fcw_read_node (fcw_node tag fields ++ extra) = NONE
Proof Cases_on `extra` >> simp[fcw_node_def,fcw_read_node_def,fcw_rows_def]
QED

Definition fcw_get_ref_def:
  fcw_get_ref ws =
    case fcw_read_node ws of
      SOME (0,[[i]]) => SOME (CFRel (cfl_phase i))
    | SOME (1,[[i]]) => SOME (CFCap i)
    | _ => NONE
End

Theorem fcw_get_ref_round[simp]:
  fcw_get_ref (fcw_ref r) = SOME r
Proof Cases_on `r` >> simp[fcw_get_ref_def,fcw_ref_def]
QED

Theorem fcw_get_ref_exact:
  fcw_get_ref ws = SOME r <=> ws = fcw_ref r
Proof
  reverse eq_tac >- simp[] >>
  simp[fcw_get_ref_def,AllCaseEqs(),fcw_read_node_exact] >>
  rpt strip_tac >> gvs[fcw_ref_def,fcw_read_node_exact]
QED

Definition fcw_get_ty_def:
  fcw_get_ty ws =
    case fcw_read_node ws of
      SOME (0,[]) => SOME FCScriptTy
    | SOME (1,[]) => SOME FCAddrTy
    | SOME (2,[a;b]) => OPTION_MAP2 FCArrow (fcw_get_ty a) (fcw_get_ty b)
    | _ => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> fs[fcw_read_node_exact] >>
  irule fcw_node_member_short >> simp[]
End

Theorem fcw_get_ty_round[simp]:
  !t. fcw_get_ty (fcw_ty t) = SOME t
Proof Induct >> simp[fcw_ty_def,Once fcw_get_ty_def]
QED

Theorem fcw_get_ty_exact:
  !t ws. fcw_get_ty ws = SOME t <=> ws = fcw_ty t
Proof
  Induct >> gen_tac >> reverse eq_tac >- simp[] >>
  simp[Once fcw_get_ty_def,AllCaseEqs(),fcw_read_node_exact] >>
  rpt strip_tac >> gvs[fcw_ty_def,fcw_read_node_exact] >> metis_tac[]
QED

Definition fcw_get_tree_def:
  fcw_get_tree ws =
    case fcw_read_node ws of
      SOME (0,[]) => SOME CFStop
    | SOME (1,[r;op;k]) =>
        OPTION_MAP2 (λref tail. CFNext ref op tail) (fcw_get_ref r) (fcw_get_tree k)
    | SOME (2,[r;[i];[v];t;e]) =>
        OPTION_BIND (fcw_get_ref r)
          (λref. OPTION_MAP2 (CFCase ref i v) (fcw_get_tree t) (fcw_get_tree e))
    | _ => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rw[] >> gvs[fcw_read_node_exact] >>
  irule fcw_node_member_short >> simp[]
End

Theorem fcw_get_tree_round[simp]:
  !t. fcw_get_tree (fcw_tree I t) = SOME t
Proof Induct >> simp[fcw_tree_def,Once fcw_get_tree_def]
QED

Theorem fcw_get_tree_exact:
  !t ws. fcw_get_tree ws = SOME t <=> ws = fcw_tree I t
Proof
  Induct >> rpt gen_tac >> reverse eq_tac >- simp[] >>
  simp[Once fcw_get_tree_def, AllCaseEqs(), fcw_get_ref_exact, fcw_read_node_exact,
       fcw_tree_def, OPTION_MAP2_SOME] >> rpt strip_tac >> gvs[fcw_tree_def,fcw_get_ref_exact,fcw_read_node_exact]
QED

Definition fcw_get_term_def:
  fcw_get_term ws =
    case fcw_read_node ws of
      SOME (0,[[i]]) => SOME (FCVar i)
    | SOME (1,[a;b]) => OPTION_MAP2 FCLam (fcw_get_ty a) (fcw_get_term b)
    | SOME (2,[f;x]) => OPTION_MAP2 FCApp (fcw_get_term f) (fcw_get_term x)
    | SOME (3,[t]) => OPTION_MAP FCScript (fcw_get_tree t)
    | SOME (4,[r]) => OPTION_MAP FCAddr (fcw_get_ref r)
    | SOME (5,[a;op]) => OPTION_MAP (λx. FCDo x op) (fcw_get_term a)
    | SOME (6,[p;q]) => OPTION_MAP2 FCSeq (fcw_get_term p) (fcw_get_term q)
    | SOME (7,[a;[i];[n];p;q]) =>
        OPTION_MAP2 (λx (y,z). FCIf x i n y z) (fcw_get_term a)
          (OPTION_MAP2 (λy z. (y,z)) (fcw_get_term p) (fcw_get_term q))
    | _ => NONE
Termination
  WF_REL_TAC `measure LENGTH` >> rpt strip_tac >>
  gvs[fcw_read_node_exact] >> irule fcw_node_member_short >> simp[]
End

Theorem fcw_get_term_round[simp]:
  ∀t. fcw_get_term (fcw_term I t) = SOME t
Proof
  Induct >> simp[Once fcw_get_term_def,fcw_term_def,
                 fcw_get_ty_round,fcw_get_ref_round,fcw_get_tree_round]
QED

Theorem fcw_get_term_sound:
  ∀ws t. fcw_get_term ws = SOME t ⇒ ws = fcw_term I t
Proof
  gen_tac >> completeInduct_on `LENGTH ws` >> rpt strip_tac >>
  pop_assum mp_tac >> simp[Once fcw_get_term_def,AllCaseEqs()] >>
  strip_tac >> gvs[fcw_read_node_exact,fcw_get_ty_exact,fcw_get_ref_exact,
                    fcw_get_tree_exact,fcw_term_def] >>
  rpt conj_tac >> first_x_assum irule >> simp[] >>
  irule fcw_node_member_short >> simp[]
QED

Theorem fcw_get_term_exact:
  ∀ws t. fcw_get_term ws = SOME t ⇔ ws = fcw_term I t
Proof metis_tac[fcw_get_term_sound,fcw_get_term_round]
QED

(* A complete syntax object admits no suffix, even if those words would
   themselves be a well-formed object. Nested action rows may contain any
   words because their boundaries came from the enclosing batch. *)
Theorem fcw_get_ty_trailing:
  extra <> [] ==> fcw_get_ty (fcw_ty t ++ extra) = NONE
Proof Cases_on `t` >> simp[fcw_ty_def,Once fcw_get_ty_def,fcw_read_node_trailing]
QED

Theorem fcw_get_ref_trailing:
  extra <> [] ==> fcw_get_ref (fcw_ref r ++ extra) = NONE
Proof Cases_on `r` >> simp[fcw_ref_def,fcw_get_ref_def,fcw_read_node_trailing]
QED

Theorem fcw_get_tree_trailing:
  extra <> [] ==> fcw_get_tree (fcw_tree I t ++ extra) = NONE
Proof Cases_on `t` >> simp[fcw_tree_def,Once fcw_get_tree_def,fcw_read_node_trailing]
QED

Theorem fcw_get_term_trailing:
  extra <> [] ==> fcw_get_term (fcw_term I t ++ extra) = NONE
Proof Cases_on `t` >> simp[fcw_term_def,Once fcw_get_term_def,fcw_read_node_trailing]
QED
