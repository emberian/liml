Theory presentationComposition
Ancestors
  residentPresentation residentReduction residentCalculus residentChecker residentConversion
  residentConvertedTyping residentConvertedSubstitution arithmetic list rich_list pair

(* These are reads of the source syntax. Let checks its argument even if the
   body ignores it. In the body, zero is bound, and SUC i names the old i. *)
Definition pc_reads_def[simp]:
  pc_reads (RVar x) i = (x = i) /\
  pc_reads (RLit n) i = F /\
  pc_reads (RKnown r q p) i = F /\
  pc_reads (RAdd a b) i = (pc_reads a i \/ pc_reads b i) /\
  pc_reads (RLet a b) i = (pc_reads a i \/ pc_reads b (SUC i)) /\
  pc_reads (RSeal r q p) i = (pc_reads r i \/ pc_reads q i \/ pc_reads p i)
End

Theorem pc_up_target[local]:
  (?i. P i /\ rc_up f i = SUC j) <=> ?i. P (SUC i) /\ f i = j
Proof
  eq_tac >> strip_tac
  >- (Cases_on `i` >> gvs[] >> metis_tac[])
  >> qexists_tac `SUC i` >> simp[]
QED

Theorem pc_reads_rename:
  !t f j. pc_reads (rc_ren f t) j <=> ?i. pc_reads t i /\ f i = j
Proof
  Induct >> simp[pc_up_target] >> metis_tac[]
QED

Theorem pc_lift_reads[local]:
  (?i. P i /\ pc_reads (rc_lift s i) (SUC j)) <=>
  ?i. P (SUC i) /\ pc_reads (s i) j
Proof
  eq_tac >> strip_tac
  >- (Cases_on `i` >> gvs[pc_reads_rename] >> metis_tac[])
  >> qexists_tac `SUC i` >> simp[pc_reads_rename]
QED

Theorem pc_lift_facts[local]:
  (?i. P i /\ MEM x (rc_facts (rc_lift s i))) <=>
  ?i. P (SUC i) /\ MEM x (rc_facts (s i))
Proof
  eq_tac >> strip_tac
  >- (Cases_on `i` >> gvs[] >> metis_tac[])
  >> qexists_tac `SUC i` >> simp[]
QED

Theorem pc_reads_substitution:
  !t s j. pc_reads (rc_sub s t) j <=> ?i. pc_reads t i /\ pc_reads (s i) j
Proof
  Induct >> simp[pc_lift_reads] >> metis_tac[]
QED

Theorem pc_facts_substitution:
  !t s x. MEM x (rc_facts (rc_sub s t)) <=>
          MEM x (rc_facts t) \/ ?i. pc_reads t i /\ MEM x (rc_facts (s i))
Proof
  Induct >> simp[pc_lift_facts] >> metis_tac[]
QED

Definition pc_observation_def:
  pc_observation t u <=>
    pr_eq t u /\ !x. MEM x (rc_facts t) <=> MEM x (rc_facts u)
End

Definition pc_equiv_def:
  pc_equiv t u <=> pc_observation t u /\ !i. pc_reads t i <=> pc_reads u i
End

Theorem pc_equiv_substitution:
  pc_equiv t u /\ (!i. pc_equiv (s i) (d i)) ==>
    pc_equiv (rc_sub s t) (rc_sub d u)
Proof
  rw[pc_equiv_def,pc_observation_def,pc_reads_substitution,pc_facts_substitution] >>
  metis_tac[pr_sub_respects]
QED

(* The two RNat residents beta-normalize to zero and themselves ask for no
   receipt. The first reads a variable in a discarded argument. Substituting
   the admitted receipt makes its otherwise invisible read observable. *)
Theorem pc_typed_counterexample:
  J r q p ==>
  let A = RGround (RLit r) (RLit q); t = RLet (RVar 0) (RLit 0);
      u = RLit 0; s = rc_one (RKnown r q p)
  in rc_infer J [A] t = SOME RNat /\ rc_infer J [A] u = SOME RNat /\
     rc_subok J [] [A] s /\
     rc_infer J [] (rc_sub s t) = SOME RNat /\ rc_infer J [] (rc_sub s u) = SOME RNat /\
     pc_observation t u /\ ~pc_equiv t u /\
     ~pc_observation (rc_sub s t) (rc_sub s u) /\
     ~rc_supported (λr q p. F) (rc_sub s t) /\ rc_supported (λr q p. F) (rc_sub s u)
Proof
  strip_tac >>
  `rc_subok J [] [RGround (RLit r) (RLit q)] (rc_one (RKnown r q p))`
    by (irule rc_open_typed >> simp[GSYM rc_infer_exact,rc_infer_def]) >>
  simp[LET_THM,rc_infer_def,rc_one_def,pc_equiv_def,pc_observation_def,
       pr_eq_iff_normal,pr_normal_def,rc_supported_def]
QED

Theorem pc_equiv_refl[simp]:
  pc_equiv t t
Proof
  simp[pc_equiv_def,pc_observation_def,pr_eq_iff_normal]
QED

Definition pc_probe_def:
  pc_probe k r i = if i = k then RKnown r 0 0 else RLit 0
End

Theorem pc_probe_fact[local]:
  MEM (r,0,0) (rc_facts (pc_probe k r i)) <=> i = k
Proof
  rw[pc_probe_def]
QED

Theorem pc_probe_reads:
  ~MEM (r,0,0) (rc_facts t) ==>
  (MEM (r,0,0) (rc_facts (rc_sub (pc_probe k r) t)) <=> pc_reads t k)
Proof
  simp[pc_facts_substitution,pc_probe_fact]
QED

Theorem pc_fresh_probe[local]:
  !(xs:(num # num # num) list). ?r. ~MEM (r,0,0) xs
Proof
  gen_tac >> qexists_tac `SUC (MAX_LIST (MAP FST xs))` >> strip_tac >>
  `MEM (SUC (MAX_LIST (MAP FST xs))) (MAP FST xs)`
    by (simp[MEM_MAP] >> metis_tac[pairTheory.FST]) >>
  drule MAX_LIST_PROPERTY >> simp[]
QED

(* Coarsest equivalence stable under arbitrary RAW substitutions that
   preserves the beta result and the checked source receipt set. The probes
   are raw terms. Typed separation for one inhabited telescope is exhibited
   by pc_typed_counterexample. *)
Theorem pc_all_substitutions:
  pc_equiv t u <=> !s. pc_observation (rc_sub s t) (rc_sub s u)
Proof
  eq_tac >- metis_tac[pc_equiv_substitution,pc_equiv_refl,pc_equiv_def] >>
  strip_tac >>
  `pc_observation t u`
    by (first_x_assum (qspec_then `RVar` mp_tac) >> simp[]) >>
  simp[pc_equiv_def] >> gen_tac >>
  qspec_then `rc_facts t ++ rc_facts u` strip_assume_tac pc_fresh_probe >>
  fs[] >>
  qpat_x_assum `!s. pc_observation _ _` (qspec_then `pc_probe i r` mp_tac) >>
  simp[pc_observation_def] >> metis_tac[pc_probe_reads]
QED


(* Insert a checked but unused receipt at one variable. The mark preserves
   the meaning of every value and hence every numeric dependent index. *)
Definition pc_mark_def:
  pc_mark k r q p i =
    if i = k then RLet (RKnown r q p) (RVar (SUC i)) else RVar i
End

Theorem pc_mark_valuation:
  rc_eval e o pc_mark k r q p = e
Proof
  simp[FUN_EQ_THM,pc_mark_def] >> rw[]
QED

Theorem pc_mark_types:
  cv_type_equal A (rc_tsub (pc_mark k r q p) A)
Proof
  Cases_on `A` >>
  simp[cv_type_equal_def,cv_index_equal_exact,rc_eval_sub,pc_mark_valuation]
QED

Theorem pc_mark_cancel[local]:
  rc_tsub (rc_one a) (rc_tren SUC A) = A
Proof
  `rc_one a o SUC = RVar` by simp[rc_one_def,FUN_EQ_THM] >>
  simp[rc_tsub_tren]
QED

Theorem pc_mark_typed:
  J r q p ==> cv_subok J G G (pc_mark k r q p)
Proof
  rw[cv_subok_def,cv_accept_def] >> qexists_tac `A` >>
  simp[pc_mark_types,GSYM cv_infer_exact] >>
  rw[pc_mark_def,cv_infer_def,pc_mark_cancel] >> metis_tac[pc_mark_cancel]
QED

Theorem pc_mark_fact[local]:
  MEM (r,q,p) (rc_facts (pc_mark k r q p i)) <=> i = k
Proof
  rw[pc_mark_def]
QED

Theorem pc_mark_reads:
  ~MEM (r,q,p) (rc_facts t) ==>
  (MEM (r,q,p) (rc_facts (rc_sub (pc_mark k r q p) t)) <=> pc_reads t k)
Proof
  simp[pc_facts_substitution,pc_mark_fact]
QED

(* The converse uses only converted, well-typed endomorphisms of the SAME
   telescope. A single new receipt can distinguish a previously invisible
   read even if the starting store has no admissible receipt of that kind. *)
Theorem pc_typed_substitutions:
  pc_equiv t u <=>
    !r s. cv_subok (rc_admits ((r,0,0)::facts)) G G s ==>
          pc_observation (rc_sub s t) (rc_sub s u)
Proof
  eq_tac >- metis_tac[pc_all_substitutions] >> strip_tac >>
  `pc_observation t u` by
    (first_x_assum (qspecl_then [`0`,`RVar`] mp_tac) >> simp[cv_sub_identity]) >>
  simp[pc_equiv_def] >> gen_tac >>
  qspec_then `rc_facts t ++ rc_facts u` strip_assume_tac pc_fresh_probe >>
  fs[] >>
  qpat_x_assum `!r s. _` (qspecl_then [`r`,`pc_mark i r 0 0`] mp_tac) >>
  `cv_subok (rc_admits ((r,0,0)::facts)) G G (pc_mark i r 0 0)`
    by (irule pc_mark_typed >> simp[rc_admits_def]) >>
  simp[pc_observation_def] >> metis_tac[pc_mark_reads]
QED


Theorem pc_lookup_tail[local]:
  (?B. rc_lookup (A::G) (SUC i) = SOME B) <=> ?B. rc_lookup G i = SOME B
Proof
  Cases_on `rc_lookup G i` >> simp[]
QED

Theorem pc_declared_reads:
  !G t A. cv_synth J G t A ==> !i. pc_reads t i ==> ?B. rc_lookup G i = SOME B
Proof
  ho_match_mp_tac cv_synth_ind >> simp[] >> rpt strip_tac >> metis_tac[pc_lookup_tail]
QED

Theorem pc_synth_requires:
  !G t A. cv_synth J G t A ==> rc_supported J t
Proof
  ho_match_mp_tac cv_synth_ind >> simp[rc_supported_def] >> metis_tac[]
QED

Theorem pc_read_admits:
  cv_accept J G t A /\ cv_subok J D G s /\ pc_reads t i ==> rc_supported J (s i)
Proof
  rw[cv_subok_def,cv_accept_def] >>
  metis_tac[pc_declared_reads,pc_synth_requires,cv_accept_def]
QED

Definition pc_saturated_def:
  pc_saturated J t <=> !r q p. J r q p ==> MEM (r,q,p) (rc_facts t)
End

Theorem pc_saturated_facts:
  cv_accept J G t A /\ cv_subok J D G s /\ pc_saturated J t ==>
  (MEM x (rc_facts (rc_sub s t)) <=> MEM x (rc_facts t))
Proof
  PairCases_on `x` >> rw[pc_facts_substitution,pc_saturated_def] >>
  metis_tac[pc_read_admits,rc_supported_def]
QED

Theorem pc_same_cut_reads:
  (!s. cv_subok J G G s ==> pc_observation (rc_sub s t) (rc_sub s u)) /\
  pc_observation t u /\ ~pc_saturated J t ==> !i. pc_reads t i = pc_reads u i
Proof
  rw[pc_saturated_def] >>
  qpat_x_assum `!s. _` (qspec_then `pc_mark i r q p` mp_tac) >>
  fs[pc_observation_def] >> metis_tac[pc_mark_reads,pc_mark_typed]
QED

(* At one fixed store a new free-variable read is observable precisely when
   a substitution can import an admitted receipt absent from the program.
   If its source already uses every admitted receipt, extra occurrences can
   change multiplicity, which the specified set observation discards. *)
Theorem pc_fixed_cut:
  cv_accept J G t A /\ cv_accept J G u B ==>
  ((!s. cv_subok J G G s ==> pc_observation (rc_sub s t) (rc_sub s u)) <=>
    pc_observation t u /\ ((!i. pc_reads t i = pc_reads u i) \/ pc_saturated J t))
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `pc_observation t u` by (first_x_assum (qspec_then `RVar` mp_tac) >>
                               simp[cv_sub_identity]) >>
      metis_tac[pc_same_cut_reads])
  >> rw[]
  >- metis_tac[pc_equiv_def,pc_all_substitutions]
  >> `pc_saturated J u` by metis_tac[pc_saturated_def,pc_observation_def] >>
     fs[pc_observation_def] >>
     metis_tac[pr_sub_respects,pr_eq_rules,pc_saturated_facts]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "presentationComposition");
