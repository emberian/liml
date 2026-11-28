Theory conversionSourceEquations
Ancestors
  conversionSource

(* The free structural equations preserve test sites and operation sites.
   Assigning meanings to guards can validate further, model-specific equations. *)
Inductive cs_struct:
  (!p. cs_struct p p) /\
  (!p q. cs_struct p q ==> cs_struct q p) /\
  (!p q r. cs_struct p q /\ cs_struct q r ==> cs_struct p r) /\
  (!p q r s. cs_struct p q /\ cs_struct r s ==>
             cs_struct (CSSeq p r) (CSSeq q s)) /\
  (!ph i v p q r s. cs_struct p q /\ cs_struct r s ==>
             cs_struct (CSIf ph i v p r) (CSIf ph i v q s)) /\
  (!p. cs_struct (CSSeq CSId p) p) /\
  (!p. cs_struct (CSSeq p CSId) p) /\
  (!p q r. cs_struct (CSSeq (CSSeq p q) r) (CSSeq p (CSSeq q r))) /\
  (!ph i v p q r. cs_struct (CSSeq (CSIf ph i v p q) r)
                      (CSIf ph i v (CSSeq p r) (CSSeq q r)))
End

val [sr,sy,st,sq,si,sl,srgt,sa,sd] = CONJUNCTS cs_struct_rules;

Definition cs_quote_def:
  cs_quote CSStop = CSId /\
  cs_quote (CSNext ph op k) = CSSeq (CSDo ph op) (cs_quote k) /\
  cs_quote (CSCase ph i v p q) = CSIf ph i v (cs_quote p) (cs_quote q)
End

Theorem cs_struct_lower:
  !p q. cs_struct p q ==> !k. cs_lower p k = cs_lower q k
Proof
  ho_match_mp_tac cs_struct_ind >> simp[cs_lower_def] >> metis_tac[]
QED

Theorem cs_compile_quote:
  !t. cs_compile (cs_quote t) = t
Proof
  Induct >> fs[cs_compile_def,cs_lower_def,cs_quote_def]
QED

Theorem cs_struct_to_tree:
  !p k. cs_struct (CSSeq p (cs_quote k)) (cs_quote (cs_lower p k))
Proof
  Induct >> simp[cs_lower_def,cs_quote_def]
  >- simp[sl]
  >- simp[sr]
  >- (rpt gen_tac >> irule st >> qexists_tac `CSSeq p (CSSeq p' (cs_quote k))` >>
      simp[sa] >> irule st >> qexists_tac `CSSeq p (cs_quote (cs_lower p' k))` >>
      simp[sq,sr])
  >> rpt gen_tac >> irule st >>
  qexists_tac `CSIf c1 n0 n (CSSeq p (cs_quote k)) (CSSeq p' (cs_quote k))` >>
  simp[sd,si]
QED

Theorem cs_normal_form:
  cs_struct p (cs_quote (cs_compile p))
Proof
  simp[cs_compile_def] >> metis_tac[cs_struct_to_tree,cs_quote_def,sy,srgt,st]
QED

Theorem cs_struct_exact:
  cs_struct p q <=> cs_compile p = cs_compile q
Proof
  eq_tac >- simp[cs_compile_def,cs_struct_lower] >>
  metis_tac[cs_normal_form,sy,st]
QED

Theorem cs_struct_semantics:
  cs_struct p q ==> cs_eval read act p st = cs_eval read act q st
Proof
  metis_tac[cs_struct_exact,cs_compile_exact]
QED
