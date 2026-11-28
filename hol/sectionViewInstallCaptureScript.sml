Theory sectionViewInstallCapture
Ancestors sectionViewInstall sectionViewInstallWire sectionDisclosureGrant sectionDisclosure list rich_list option pair arithmetic

(* A missing route and an empty route answer every offset request identically.
   Capture uses only the size of an existing route and never allocates payloads
   proportional to a supplied numeric length. *)
Definition svic_steps_def:
  svic_steps paths token = case paths token of NONE => [] | SOME ps => ps
End
Definition svic_rows_def:
  svic_rows paths NONE = [] /\
  svic_rows paths (SOME rows) =
    MAP (λ(b:bool,t:num). (if b then 1n else 0,t,LENGTH (svic_steps paths t))) rows
End

Theorem svic_class:
  svi_class (IS_SOME supp) (svic_rows paths supp) = supp
Proof
  Cases_on `supp` >> simp[svi_class_def,svic_rows_def] >>
  Induct_on `x` >> simp[] >> PairCases >> simp[] >> Cases_on `h0` >> simp[]
QED

Theorem svic_archive:
  svi_archive (svic_rows paths supp) (λt. SOME (svic_steps paths t))
Proof
  Cases_on `supp` >> simp[svi_archive_def,svi_lengths_def,svic_rows_def,MEM_MAP,EXISTS_PROD] >>
  metis_tac[PAIR_EQ]
QED

Theorem svic_valid:
  svi_valid (svic_rows paths supp) hops <=>
    ALL_DISTINCT (MAP (λ(tok,off,idx,label). idx) hops)
Proof
  `svi_consistent (svi_lengths (svic_rows paths supp))` by metis_tac[svic_archive,svi_archive_consistent] >>
  `!b:bool. (if b then 1n else 0) < 2` by (Cases >> simp[]) >>
  simp[svi_valid_def] >> Cases_on `supp` >>
  simp[svic_rows_def] >> simp[EVERY_MAP,EVERY_MEM,FORALL_PROD,combinTheory.o_DEF]
QED

Theorem svic_openable:
  sdc_openable supp (λt. SOME (svic_steps paths t)) tok offset =
  sdc_openable supp paths tok offset
Proof Cases_on `paths tok` >> simp[sdc_openable_def,svic_steps_def]
QED

Theorem svic_same_rule:
  sdc_emit classes (λt. SOME (svic_steps paths t)) grant =
  sdc_emit classes paths grant
Proof
  irule sdc_emit_agrees >> Cases_on `grant` >> simp[sdc_agree_def,svic_openable]
QED

Definition svic_hop_def:
  svic_hop (SDGrantHop tok off idx label) = (tok:num,off,idx,label)
End
Theorem svic_hops[simp]:
  !hs. MAP svi_grant_hop (MAP svic_hop hs) = hs
Proof Induct >> simp[] >> Cases >> simp[svi_grant_hop_def,svic_hop_def]
QED

(* Starting from any private class dictionary, route dictionary, actual
   position and receiver-authored grant gives the same released row. Only
   its chosen point and the lengths of the relevant routes are needed. *)
Theorem svic_capture_exact:
  svi_project name reading (IS_SOME (classes point)) (svic_rows paths (classes point))
              origin (MAP svic_hop grants) =
  sdc_emit classes paths (SDGrant name point reading origin grants)
Proof
  `svi_project name reading (IS_SOME (classes point)) (svic_rows paths (classes point))
      origin (MAP svic_hop grants) = sdc_emit classes (λt. SOME (svic_steps paths t))
        (SDGrant name point reading origin (MAP svi_grant_hop (MAP svic_hop grants)))` by
    (irule svi_project_emit >> simp[svic_class,svic_archive]) >>
  fs[svic_same_rule]
QED

Theorem svic_execute:
  ALL_DISTINCT (MAP (λ(tok,off,idx,label). idx) (MAP svic_hop grants)) ==>
  svi_service (svi_packet name reading (IS_SOME (classes point))
    (svic_rows paths (classes point)) origin (MAP svic_hop grants)) =
  svi_reply (sdc_emit classes paths (SDGrant name point reading origin grants))
Proof
  strip_tac >>
  `IS_SOME (classes point) \/ svic_rows paths (classes point) = []` by
    (Cases_on `classes point` >> simp[svic_rows_def]) >>
  simp[svi_execute,svic_valid,svic_capture_exact]
QED
