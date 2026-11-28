Theory scopedFamilyName
Ancestors
  scopedReplyFamily scopedFamilyCaseWords scopedOperationWords
  scopedOperationProgram scopedOperationDispatch list option pair arithmetic

(* A family is admitted only at the outer result position. Issuer, serial,
   argument type, provider address and binding epoch keep their fixed ABI. *)
Datatype:
  sfn_result = SFNFixed so_type | SFNFamily sf_edition
End
Datatype:
  sfn_op = SFNOp (num # num) num so_type sfn_result
End
Datatype:
  sfn_export = SFNDeclaration sfn_op | SFNHandler sfn_op (num # num) num
End

Definition sfn_result_words_def:
  sfn_result_words (SFNFixed b) = sow_type b /\
  sfn_result_words (SFNFamily (SFEdition b e cs)) = 3n::(sow_type b ++ e::sfk_cases cs)
End
Definition sfn_op_words_def:
  sfn_op_words (SFNOp (v,f) n a b) =
    1n::v::f::n::(sow_type a ++ sfn_result_words b)
End
Definition sfn_words_def:
  sfn_words (SFNDeclaration opid) = sfn_op_words opid /\
  sfn_words (SFNHandler opid (v,f) epoch) = 2n::v::f::epoch::sfn_op_words opid
End

Definition sfn_edition_tail_def:
  sfn_edition_tail carrier [] = NONE /\
  sfn_edition_tail carrier (e::cs) = OPTION_MAP
    (λ(rows,rest). (SFEdition carrier e rows,rest)) (sfk_get_cases cs)
End
Definition sfn_edition_take_def:
  sfn_edition_take ws =
    OPTION_BIND (sow_get ws) (λ(b,rest). sfn_edition_tail b rest)
End
Definition sfn_result_take_def:
  sfn_result_take [] = NONE /\
  sfn_result_take (t::ws) =
    if t = 3 then OPTION_MAP (λ(e,rest). (SFNFamily e,rest)) (sfn_edition_take ws)
    else OPTION_MAP (λ(b,rest). (SFNFixed b,rest)) (sow_get (t::ws))
End
Definition sfn_op_take_def:
  sfn_op_take ws = case ws of tag::v::f::n::xs =>
    (if tag = 1 then OPTION_BIND (sow_get xs) (λ(a,ys).
       OPTION_MAP (λ(b,zs). (SFNOp (v,f) n a b,zs)) (sfn_result_take ys)) else NONE)
    | _ => NONE
End
Definition sfn_pop_def:
  sfn_pop ws = case ws of tag::v::f::epoch::xs =>
    (if tag = 2 then OPTION_MAP (λ(opid,rest). (SFNHandler opid (v,f) epoch,rest))
                                  (sfn_op_take xs)
     else OPTION_MAP (λ(opid,rest). (SFNDeclaration opid,rest)) (sfn_op_take ws))
    | _ => NONE
End

Theorem sfn_edition_tail_exact:
  sfn_edition_tail b ws = SOME (SFEdition a e cs,rest) <=>
    a = b /\ ws = e::(sfk_cases cs ++ rest)
Proof
  Cases_on `ws` >> simp[sfn_edition_tail_def,OPTION_MAP_EQ_SOME,EXISTS_PROD,
                         sfk_get_cases_exact] >> metis_tac[]
QED
Theorem sfn_edition_take_exact:
  sfn_edition_take ws = SOME (SFEdition a e cs,rest) <=>
    ws = sow_type a ++ e::(sfk_cases cs ++ rest)
Proof
  simp[sfn_edition_take_def,OPTION_BIND_SOME,EXISTS_PROD,
       sow_get_exact,sfn_edition_tail_exact] >> metis_tac[]
QED

Theorem sfn_result_take_exact:
  sfn_result_take ws = SOME (b,rest) <=> ws = sfn_result_words b ++ rest
Proof
  Cases_on `b`
  >- (Cases_on `s` >> Cases_on `ws` >>
      simp[sfn_result_take_def,sfn_result_words_def,sow_type_def] >>
      rw[OPTION_MAP_EQ_SOME,EXISTS_PROD,sow_get_exact,sow_type_def]) >>
  Cases_on `s` >> Cases_on `ws` >> simp[sfn_result_take_def,sfn_result_words_def] >>
  rw[OPTION_MAP_EQ_SOME,EXISTS_PROD,sfn_edition_take_exact,APPEND_ASSOC]
QED

Theorem sfn_op_take_exact:
  sfn_op_take ws = SOME (opid,rest) <=> ws = sfn_op_words opid ++ rest
Proof
  Cases_on `opid` >> rename1 `SFNOp addr serial a b` >> PairCases_on `addr` >>
  Cases_on `ws` >> simp[sfn_op_take_def,sfn_op_words_def] >>
  Cases_on `t` >> simp[sfn_op_take_def] >> Cases_on `t'` >> simp[sfn_op_take_def] >>
  Cases_on `t` >> simp[sfn_op_take_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,
    EXISTS_PROD,sow_get_exact,sfn_result_take_exact] >>
  BasicProvers.every_case_tac >> gvs[OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,
    EXISTS_PROD,sow_get_exact,sfn_result_take_exact] >> metis_tac[APPEND_ASSOC]
QED

Theorem sfn_pop_exact:
  sfn_pop ws = SOME (h,rest) <=> ws = sfn_words h ++ rest
Proof
  Cases_on `h` >> Cases_on `s` >>
  PairCases_on `p` >> TRY (PairCases_on `p'`) >>
  Cases_on `ws` >> simp[sfn_pop_def,sfn_words_def,sfn_op_words_def] >>
  Cases_on `t` >> simp[sfn_pop_def] >> Cases_on `t'` >> simp[sfn_pop_def] >>
  Cases_on `t` >> simp[sfn_pop_def,OPTION_MAP_EQ_SOME,EXISTS_PROD,
                       sfn_op_take_exact,sfn_words_def,sfn_op_words_def] >>
  rw[OPTION_MAP_EQ_SOME,EXISTS_PROD,sfn_op_take_exact,sfn_op_words_def] >> metis_tac[]
QED

Definition sfn_result_wf_def:
  sfn_result_wf (SFNFixed a) = T /\ sfn_result_wf (SFNFamily e) = sf_wf e
End
Definition sfn_op_wf_def:
  sfn_op_wf (SFNOp issuer serial a b) = sfn_result_wf b
End
Definition sfn_wf_def:
  sfn_wf (SFNDeclaration opid) = sfn_op_wf opid /\
  sfn_wf (SFNHandler opid site epoch) = sfn_op_wf opid
End
Definition sfn_decode_def:
  sfn_decode ws = case sfn_pop ws of
    SOME(h,[]) => if sfn_wf h then SOME h else NONE | _ => NONE
End

Theorem sfn_words_injective[simp]:
  sfn_words h = sfn_words k <=> h = k
Proof
  `sfn_pop (sfn_words h) = SOME(h,[]) /\ sfn_pop (sfn_words k) = SOME(k,[])`
    by simp[sfn_pop_exact] >> metis_tac[optionTheory.SOME_11,PAIR_EQ]
QED
Theorem sfn_decode_exact:
  sfn_decode ws = SOME h <=> ws = sfn_words h /\ sfn_wf h
Proof simp[sfn_decode_def,AllCaseEqs(),EXISTS_PROD,sfn_pop_exact] >> metis_tac[]
QED
Theorem sfn_rejects_trailing:
  tail <> [] ==> sfn_decode (sfn_words h ++ tail) = NONE
Proof
  strip_tac >>
  `sfn_pop (sfn_words h ++ tail) = SOME(h,tail)` by simp[sfn_pop_exact] >>
  Cases_on `tail` >> gvs[sfn_decode_def]
QED

Theorem sfn_handler_pins:
  sfn_words (SFNHandler (SFNOp issuer serial a (SFNFamily (SFEdition b e cs))) site epoch) =
  sfn_words (SFNHandler (SFNOp issuer' serial' a' (SFNFamily (SFEdition b' e' cs'))) site' epoch') <=>
    issuer = issuer' /\ serial = serial' /\ a = a' /\ b = b' /\
    e = e' /\ cs = cs' /\ site = site' /\ epoch = epoch'
Proof simp[] >> metis_tac[]
QED

Theorem sfn_extension_changes_name:
  sf_extends old fresh ==>
  sfn_words (SFNDeclaration (SFNOp issuer serial a (SFNFamily old))) <>
  sfn_words (SFNDeclaration (SFNOp issuer serial a (SFNFamily fresh)))
Proof Cases_on `old` >> Cases_on `fresh` >> rw[sf_extends_def] >> decide_tac
QED

Definition sfn_fixed_op_def:
  sfn_fixed_op (SODOp issuer n a b) = SFNOp issuer n a (SFNFixed b)
End
Definition sfn_fixed_def:
  sfn_fixed (SODeclaration opid) = SFNDeclaration (sfn_fixed_op opid) /\
  sfn_fixed (SOHandler (SODBinding opid site epoch)) =
    SFNHandler (sfn_fixed_op opid) site epoch
End
Theorem sfn_fixed_op_words[simp]:
  sfn_op_words (sfn_fixed_op opid) = sow_op opid /\ sfn_op_wf (sfn_fixed_op opid)
Proof
  Cases_on `opid` >> PairCases_on `p` >>
  simp[sfn_fixed_op_def,sfn_op_words_def,sow_op_def,sfn_result_words_def,
       sfn_op_wf_def,sfn_result_wf_def]
QED
Theorem sfn_old_names:
  sfn_words (sfn_fixed h) = sow_words h /\ sfn_wf (sfn_fixed h)
Proof
  Cases_on `h` >> simp[sfn_fixed_def,sfn_words_def,sow_words_def,sfn_wf_def] >>
  Cases_on `s` >> PairCases_on `p` >>
  simp[sfn_fixed_def,sfn_words_def,sow_words_def,sfn_wf_def]
QED
Theorem sfn_decode_fixed:
  sfn_decode (sow_words h) = SOME (sfn_fixed h)
Proof simp[sfn_decode_exact,sfn_old_names]
QED

(* Both spellings select the argument column of the outer return, even on
   a malformed environment. A holder of one declared program can therefore
   get the same observations at every cut and still distinguish its export. *)
Theorem sfn_equal_observations_distinct_names:
  let ca = SFCase i g r q SFArg; cb = SFCase i g r q (SFReceipt 6);
      ea = SFEdition b e [ca]; eb = SFEdition b e [cb]
  in
    (!env. sf_require env [ca] = sf_require env [cb]) /\
    (!fs request row journal.
       sf_gate fs ea request row journal = sf_gate fs eb request row journal) /\
    sfn_words (SFNDeclaration (SFNOp issuer serial a (SFNFamily ea))) <>
    sfn_words (SFNDeclaration (SFNOp issuer serial a (SFNFamily eb)))
Proof
  simp[LET_THM,sf_gate_def,sf_wf_def,sf_case_wf_def,sf_id_def,sf_type_def,
       sf_require_def,sf_require_with_def,sf_one_def,sf_eval_def,sf_lower_def]
QED
