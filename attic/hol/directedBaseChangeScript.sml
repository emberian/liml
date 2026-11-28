Theory directedBaseChange
Ancestors
  carryAlgebra fiberComprehension liveVat portView vatComposition pred_set combin pair option

(* The comprehension doctrine applied to the actual partial restriction of a
   carry. The choice of a reconstructor matters: Π transports programs and
   reads their results at a particular lifted argument. *)
Definition lift_family_def:
  lift_family r a x <=> x IN carry_fiber r a
End

(* A reconstructor is actual data which chooses lifts coherently enough to
   recover both the endpoint and its particular source. *)
Definition reconstructs_def:
  reconstructs r s h k recover <=>
    (!a x. x IN carry_fiber r (k a) ==>
           recover a x IN carry_fiber s a /\ h (recover a x) = x) /\
    (!a y. y IN carry_fiber s a ==> recover a (h y) = y)
End

Theorem reconstruction_pasting:
  fc_typed (lift_family s) (lift_family t) l (λa y. g y) /\ reconstructs r s h k recover /\ reconstructs s t g l inn ==>
  reconstructs r t (h o g) (k o l) (λa x. inn a (recover (l a) x))
Proof
  simp[reconstructs_def,fc_typed_def,lift_family_def] >> metis_tac[]
QED

Definition section_of_def:
  section_of r V a f <=> !x. x IN carry_fiber r a ==> V x (f x)
End

Theorem section_base_change:
  fc_typed (lift_family r) (lift_family s) k (λa y. h y) /\ reconstructs r s h k recover ==>
  (!f. section_of r V (k a) f ==> section_of s (λy. V (h y)) a (f o h)) /\
  (!g. section_of s (λy. V (h y)) a g ==> section_of r V (k a) (g o recover a)) /\
  (!f x. x IN carry_fiber r (k a) ==> (f o h o recover a) x = f x) /\
  (!g y. y IN carry_fiber s a ==> (g o recover a o h) y = g y)
Proof
  simp[fc_typed_def,lift_family_def,reconstructs_def,section_of_def] >> metis_tac[]
QED

(* Growth admits every old board point, but two different lifts over left
   share an ancestor. Logical base change therefore holds on that square
   while reconstruction of a chosen lift fails. *)
Definition growth_side_def:
  growth_side (Old p) = p /\ growth_side Arrival = Lhs
End

Theorem growth_side_is_actual_pull:
  !x. Old (growth_side x) = pull Grow x
Proof
  Cases >> simp[growth_side_def,pull_def]
QED

Theorem growth_cover:
  fc_typed (lift_family SOME) (lift_family (SOME o growth_side)) I (λa y. growth_side y) /\
  fc_onto (lift_family SOME) (lift_family (SOME o growth_side)) I (λa y. growth_side y)
Proof
  simp[fc_typed_def,fc_onto_def,lift_family_def,carry_fiber_def] >>
  gen_tac >> qexists_tac `Old a` >> simp[growth_side_def]
QED

Theorem growth_has_no_reconstructor:
  ~reconstructs SOME (SOME o growth_side) growth_side I recover
Proof
  strip_tac >> fs[reconstructs_def,carry_fiber_def] >>
  qpat_x_assum `!y. recover _ _ = y` (fn th =>
    mp_tac (Q.SPEC `Old Lhs` th) >> mp_tac (Q.SPEC `Arrival` th)) >>
  simp[growth_side_def]
QED

Theorem growth_propositions_and_selected_points:
  (!P a. fc_some (lift_family (SOME o growth_side)) (λe y. P e (growth_side y)) a <=>
         fc_some (lift_family SOME) P a) /\
  (!P a. fc_every (lift_family (SOME o growth_side)) (λe y. P e (growth_side y)) a <=>
         fc_every (lift_family SOME) P a) /\
  ~(?recover. reconstructs SOME (SOME o growth_side) growth_side I recover)
Proof
  conj_tac >- (mp_tac (MATCH_MP fc_some_exact_base_change (CONJUNCT1 growth_cover)) >>
               simp[growth_cover]) >>
  conj_tac >- (mp_tac (MATCH_MP fc_every_exact_base_change (CONJUNCT1 growth_cover)) >>
               simp[growth_cover]) >>
  simp[growth_has_no_reconstructor]
QED

Theorem arrival_distinguishes_old_inclusion:
  fc_some (lift_family (SOME o growth_side)) (λa x. x = Arrival) Lhs /\
  ~fc_some (lift_family SOME) (λa p. Old p = Arrival) Lhs
Proof
  simp[fc_some_def,lift_family_def,carry_fiber_def,growth_side_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "directedBaseChange");
