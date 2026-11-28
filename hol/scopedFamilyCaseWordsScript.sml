Theory scopedFamilyCaseWords
Ancestors scopedReplyFamily scopedFamilyExprWords list option pair arithmetic

(* An identifier and four self-delimiting programs form one case. The count
   below measures cases, so arbitrary-width programs need no outer lengths. *)
Definition sfk_row_def:
  sfk_row (SFCase id guard root query witness) =
    id :: (sfw_expr guard ++ sfw_expr root ++ sfw_expr query ++ sfw_expr witness)
End

Definition sfk_get_row_def:
  sfk_get_row [] = NONE /\
  sfk_get_row (id::ws) =
    OPTION_BIND (sfw_get_expr ws) (λ(guard,s1).
    OPTION_BIND (sfw_get_expr s1) (λ(root,s2).
    OPTION_BIND (sfw_get_expr s2) (λ(query,s3).
    OPTION_MAP (λ(witness,rest). (SFCase id guard root query witness,rest))
               (sfw_get_expr s3))))
End

Theorem sfk_get_row_exact:
  sfk_get_row ws = SOME (c,rest) <=> ws = sfk_row c ++ rest
Proof
  Cases_on `c` >> Cases_on `ws` >>
  simp[sfk_row_def,sfk_get_row_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,
       EXISTS_PROD,sfw_get_expr_exact,APPEND_ASSOC] >>
  metis_tac[APPEND_ASSOC]
QED

Definition sfk_rows_def:
  sfk_rows [] = [] /\
  sfk_rows (c::cs) = sfk_row c ++ sfk_rows cs
End

Definition sfk_take_rows_def:
  sfk_take_rows 0 ws = SOME ([],ws) /\
  sfk_take_rows (SUC n) ws =
    OPTION_BIND (sfk_get_row ws) (λ(c,more).
      OPTION_MAP (λ(cs,rest). (c::cs,rest)) (sfk_take_rows n more))
End

Theorem sfk_take_rows_exact:
  !ws cs rest. sfk_take_rows n ws = SOME (cs,rest) <=>
    LENGTH cs = n /\ ws = sfk_rows cs ++ rest
Proof
  Induct_on `n` >> Cases_on `cs` >>
  simp[sfk_take_rows_def,sfk_rows_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,
       EXISTS_PROD,sfk_get_row_exact,APPEND_ASSOC] >>
  metis_tac[APPEND_ASSOC]
QED

Definition sfk_cases_def:
  sfk_cases cs = LENGTH cs :: sfk_rows cs
End

Definition sfk_get_cases_def:
  sfk_get_cases [] = NONE /\
  sfk_get_cases (n::ws) = sfk_take_rows n ws
End

Theorem sfk_get_cases_exact:
  sfk_get_cases ws = SOME (cs,rest) <=> ws = sfk_cases cs ++ rest
Proof
  Cases_on `ws` >> simp[sfk_get_cases_def,sfk_cases_def,sfk_take_rows_exact] >>
  metis_tac[]
QED

Theorem sfk_get_cases_emitted[simp]:
  sfk_get_cases (sfk_cases cs ++ rest) = SOME (cs,rest)
Proof simp[sfk_get_cases_exact]
QED

Theorem sfk_cases_injective[simp]:
  sfk_cases cs = sfk_cases ds <=> cs = ds
Proof metis_tac[APPEND_NIL,sfk_get_cases_emitted,SOME_11,PAIR_EQ]
QED

Theorem sfk_rows_append[simp]:
  sfk_rows (old ++ fresh) = sfk_rows old ++ sfk_rows fresh
Proof Induct_on `old` >> simp[sfk_rows_def,APPEND_ASSOC]
QED

(* Growth changes the leading count. A reader resuming immediately after
   that count can recover the entire old prefix, with every new case still
   on the tape and any following request fields untouched. *)
Theorem sfk_growth_cut:
  sfk_cases (old ++ fresh) =
    (LENGTH old + LENGTH fresh) :: (sfk_rows old ++ sfk_rows fresh) /\
  sfk_take_rows (LENGTH old) (TL (sfk_cases (old ++ fresh)) ++ suffix) =
    SOME (old, sfk_rows fresh ++ suffix)
Proof simp[sfk_cases_def,sfk_take_rows_exact,APPEND_ASSOC]
QED

Theorem sfk_growth_lookup:
  FIND pred old = SOME c ==>
  FIND pred (old ++ fresh) = SOME c
Proof Induct_on `old` >> simp[FIND_thm] >> rw[]
QED

Theorem sfk_unique_lookup:
  !cs c. ALL_DISTINCT (MAP sf_id cs) /\ MEM c cs ==>
    FIND (λrow. sf_id row = sf_id c) cs = SOME c
Proof
  Induct >> simp[FIND_thm] >> rw[] >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem sfk_growth_named:
  ALL_DISTINCT (MAP sf_id (old ++ fresh)) /\ MEM c old ==>
    FIND (λrow. sf_id row = sf_id c) (old ++ fresh) = SOME c /\
    ~MEM (sf_id c) (MAP sf_id fresh)
Proof
  strip_tac >> conj_tac
  >- (irule sfk_unique_lookup >> simp[]) >>
  gvs[MAP_APPEND,ALL_DISTINCT_APPEND,MEM_MAP] >> metis_tac[]
QED

(* The semantic extension relation checks the new edition's carrier, version,
   typing and unique names. Its ordered extension is visible on the wire even
   when an old case is inactive on the current journal. *)
Theorem sfk_edition_preserves_programs:
  sf_extends (SFEdition A v old) (SFEdition B u current) ==>
  ?fresh. current = old ++ fresh /\
    sfk_take_rows (LENGTH old) (TL (sfk_cases current) ++ rest) =
      SOME (old,sfk_rows fresh ++ rest) /\
    !c. MEM c old ==>
      FIND (λrow. sf_id row = sf_id c) current = SOME c
Proof
  rw[sf_extends_def] >> gvs[sf_wf_def,sfk_growth_cut] >>
  rpt strip_tac >> irule sfk_unique_lookup >> simp[]
QED
