Theory scopedOperationWords
Ancestors scopedOperationDispatch scopedOperationProgram list option pair arithmetic

Definition sow_type_def:
  sow_type SONat = [0n] /\ sow_type SOBool = [1] /\
  sow_type (SOPair a b) = 2::(sow_type a ++ sow_type b)
End

(* One unit of fuel per nesting level suffices. Taking the packet length
   bounds recursion on malformed prefixes as well as on emitted types. *)
Definition sow_take_def:
  sow_take 0 (ws:num list) = NONE /\
  sow_take (SUC n) [] = NONE /\
  sow_take (SUC n) (t::ws) =
    if t = 0 then SOME (SONat,ws) else if t = 1 then SOME (SOBool,ws)
    else if t = 2 then
      OPTION_BIND (sow_take n ws) (λ(a,ys).
        OPTION_MAP (λ(b,zs). (SOPair a b,zs)) (sow_take n ys))
    else NONE
End

Theorem sow_take_sound:
  !n ws a rest. sow_take n ws = SOME (a,rest) ==> ws = sow_type a ++ rest
Proof
  Induct >> simp[sow_take_def] >> Cases_on `ws` >> simp[sow_take_def] >>
  rw[] >> gvs[sow_type_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,EXISTS_PROD] >>
  PairCases_on `x` >> gvs[OPTION_MAP_EQ_SOME] >> PairCases_on `z` >> gvs[] >>
  res_tac >> gvs[sow_type_def,APPEND_ASSOC]
QED

Theorem sow_take_emitted:
  !a n rest. LENGTH (sow_type a) <= n ==>
    sow_take n (sow_type a ++ rest) = SOME (a,rest)
Proof
  Induct >> Cases_on `n` >> rw[sow_type_def,sow_take_def] >>
  qexists_tac `(a, sow_type a' ++ rest)` >>
  `LENGTH (sow_type a) <= n' /\ LENGTH (sow_type a') <= n'` by decide_tac >>
  conj_tac >- (once_rewrite_tac[GSYM APPEND_ASSOC] >> first_assum irule >> simp[]) >> simp[]
QED

Definition sow_get_def:
  sow_get ws = sow_take (LENGTH ws) ws
End

Theorem sow_get_exact:
  sow_get ws = SOME (a,rest) <=> ws = sow_type a ++ rest
Proof
  rw[sow_get_def] >> eq_tac >> strip_tac
  >- metis_tac[sow_take_sound] >>
  gvs[] >> irule sow_take_emitted >> simp[]
QED

Theorem sow_type_prefix_unique:
  sow_type a ++ xs = sow_type b ++ ys <=> a = b /\ xs = ys
Proof metis_tac[sow_get_exact,optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Datatype:
  sow_export = SODeclaration sod_op | SOHandler sod_binding
End
Definition sow_op_def:
  sow_op (SODOp (v,f) n a b) = 1n::v::f::n::(sow_type a ++ sow_type b)
End
Definition sow_words_def:
  sow_words (SODeclaration opid) = sow_op opid /\
  sow_words (SOHandler (SODBinding opid (v,f) epoch)) = 2n::v::f::epoch::sow_op opid
End
Definition sow_op_take_def:
  sow_op_take ws = case ws of tag::v::f::n::xs =>
    (if tag = 1 then OPTION_BIND (sow_get xs) (λ(a,ys).
       OPTION_MAP (λ(b,zs). (SODOp (v,f) n a b,zs)) (sow_get ys)) else NONE)
    | _ => NONE
End

Theorem sow_op_exact:
  sow_op_take ws = SOME (opid,rest) <=> ws = sow_op opid ++ rest
Proof
  Cases_on `opid` >> rename1 `SODOp addr serial a b` >> PairCases_on `addr` >>
  Cases_on `ws` >> simp[sow_op_take_def,sow_op_def] >>
  Cases_on `t` >> simp[sow_op_take_def] >> Cases_on `t'` >> simp[sow_op_take_def] >>
  Cases_on `t` >> simp[sow_op_take_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,EXISTS_PROD,sow_get_exact] >>
  metis_tac[APPEND_ASSOC]
QED

Definition sow_pop_def:
  sow_pop ws = case ws of tag::v::f::epoch::rest =>
     (if tag = 2 then OPTION_MAP (λ(opid,r). (SOHandler (SODBinding opid (v,f) epoch),r)) (sow_op_take rest)
      else OPTION_MAP (λ(opid,r). (SODeclaration opid,r)) (sow_op_take ws))
    | _ => NONE
End

Theorem sow_pop_exact:
  sow_pop ws = SOME (handle,rest) <=> ws = sow_words handle ++ rest
Proof
  Cases_on `handle` >> Cases_on `s` >> PairCases_on `p` >>
  simp[sow_pop_def,sow_op_exact,sow_op_def,sow_words_def,AllCaseEqs(),OPTION_MAP_EQ_SOME,EXISTS_PROD] >>
  eq_tac >> strip_tac >> gvs[]
QED

Definition sow_decode_def:
  sow_decode ws = case sow_pop ws of SOME (h,[]) => SOME h | _ => NONE
End
Theorem sow_decode_exact:
  sow_decode ws = SOME h <=> ws = sow_words h
Proof simp[sow_decode_def,AllCaseEqs(),EXISTS_PROD,sow_pop_exact]
QED
Theorem sow_injective[simp]:
  sow_words h = sow_words k <=> h = k
Proof metis_tac[sow_decode_exact,optionTheory.SOME_11]
QED
Theorem sow_rejects_trailing:
  tail <> [] ==> sow_decode (sow_words h ++ tail) = NONE
Proof
  strip_tac >> `sow_pop (sow_words h ++ tail) = SOME (h,tail)` by simp[sow_pop_exact] >>
  Cases_on `tail` >> gvs[sow_decode_def]
QED

Theorem sow_rejects_malformed:
  sow_decode ws = NONE <=> !h. ws <> sow_words h
Proof Cases_on `sow_decode ws` >> simp[] >> metis_tac[sow_decode_exact,optionTheory.NOT_SOME_NONE]
QED
