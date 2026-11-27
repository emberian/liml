Theory fiberComprehension
Ancestors
  pair pred_set witnessTransport commonWitness residentFamilies option

(* A family over a world is a predicate on the ambient carrier of each
   fiber. Quantification and equality of sections observe typed inputs.
   No arbitrary inhabitant of an empty fiber is ever selected. *)
Definition fc_lift_def:
  fc_lift f g p = (f (FST p),g (FST p) (SND p))
End

Definition fc_typed_def:
  fc_typed A B f g <=> !d y. B d y ==> A (f d) (g d y)
End

Definition fc_onto_def:
  fc_onto A B f g <=> !d x. A (f d) x ==> ?y. B d y /\ g d y = x
End

Definition fc_cartesian_def:
  fc_cartesian A B f g <=>
    fc_typed A B f g /\ !d x. A (f d) x ==> ?!y. B d y /\ g d y = x
End

Theorem fc_substitute_pair:
  fc_lift f g o fam_pair_sub k b = fam_pair_sub (f o k) (λe. g (k e) (b e))
Proof
  simp[fam_pair_sub_def,fc_lift_def,FUN_EQ_THM]
QED

Theorem fc_lift_composes:
  (fc_lift I (λd y. y) = I) /\
  fc_lift f g o fc_lift k j = fc_lift (f o k) (λe z. g (k e) (j e z)) /\
  FST o fc_lift f g = f o FST
Proof
  simp[FUN_EQ_THM,fc_lift_def]
QED

Theorem fc_total_action:
  fc_typed A B f g <=>
    !p. fam_ctx_ext (λc. T) B p ==> fam_ctx_ext (λc. T) A (fc_lift f g p)
Proof
  simp[fam_ctx_ext_def,fc_typed_def,fc_lift_def,FORALL_PROD]
QED

(* Genuine context substitution has a cartesian comprehension square:
   each fiber over d is literally A(f d). A general resident relation
   may split, create, or hide representatives and has weaker laws. *)
Theorem fc_pull_is_cartesian:
  fc_cartesian A (fam_reindex f A) f (λd y. y)
Proof
  simp[fc_cartesian_def,fc_typed_def,fam_reindex_def,EXISTS_UNIQUE_THM]
QED

Theorem fc_square_composition:
  (fc_typed A B f g /\ fc_typed B C k j ==>
   fc_typed A C (f o k) (λe z. g (k e) (j e z))) /\
  (fc_onto A B f g /\ fc_onto B C k j ==>
   fc_onto A C (f o k) (λe z. g (k e) (j e z))) /\
  (fc_cartesian A B f g /\ fc_cartesian B C k j ==>
   fc_cartesian A C (f o k) (λe z. g (k e) (j e z)))
Proof
  simp[fc_typed_def,fc_onto_def,fc_cartesian_def,EXISTS_UNIQUE_THM] >> metis_tac[]
QED

(* The cartesian condition supplies the universal lifting rule for arbitrary
   cones of admissible substitutions. Definite description below is applied
   only where the fiber admits a unique lift. The mediator is a partial map,
   so uniqueness is literal function equality even for restricted contexts. *)
Definition fc_cone_def:
  fc_cone B g C base point lift <=>
    !u. if C u then ?y. lift u = SOME y /\ B (base u) y /\ g (base u) y = point u
        else lift u = NONE
End

Definition fc_mediator_def:
  fc_mediator B g C base point u =
    if C u then SOME (@y. B (base u) y /\ g (base u) y = point u)
    else NONE
End

Theorem fc_cone_exists:
  fc_cartesian A B f g /\ (!u. C u ==> A (f (base u)) (point u)) ==>
  fc_cone B g C base point (fc_mediator B g C base point)
Proof
  simp[fc_cartesian_def,EXISTS_UNIQUE_THM,fc_cone_def,fc_mediator_def] >>
  strip_tac >> gen_tac >> strip_tac >> CONV_TAC SELECT_CONV >> metis_tac[]
QED

Theorem fc_cone_unique:
  fc_cartesian A B f g /\ (!u. C u ==> A (f (base u)) (point u)) /\
  fc_cone B g C base point h /\ fc_cone B g C base point k ==> h = k
Proof
  simp[fc_cartesian_def,EXISTS_UNIQUE_THM,fc_cone_def,FUN_EQ_THM] >>
  rpt strip_tac >> Cases_on `C x` >> metis_tac[]
QED

Theorem fc_cone_at_one_point:
  (?!lift. fc_cone B g (K T) (K d) (K x) lift) ==> ?!y. B d y /\ g d y = x
Proof
  simp[EXISTS_UNIQUE_THM,fc_cone_def] >> strip_tac >> conj_tac
  >- metis_tac[] >>
  map_every qx_gen_tac [`a`,`b`] >> strip_tac >>
  first_x_assum (qspecl_then [`K (SOME a)`,`K (SOME b)`] mp_tac) >>
  simp[FUN_EQ_THM]
QED

Theorem fc_cartesian_comprehension_ump:
  fc_typed A B f g ==>
  (fc_cartesian A B f g <=>
   !C base point. (!u. C u ==> A (f (base u)) (point u)) ==>
      ?!lift. fc_cone B g C base point lift)
Proof
  strip_tac >> eq_tac
  >- (simp[EXISTS_UNIQUE_THM] >> metis_tac[fc_cone_exists,fc_cone_unique]) >>
  strip_tac >> simp[fc_cartesian_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`K T`,`K d`,`K x`] mp_tac) >>
  simp[] >> metis_tac[fc_cone_at_one_point]
QED

(* Quantifiers in the truth-valued doctrine. P c x is a proposition at
   an extended context and Q c is a proposition in the base. *)
Definition fc_some_def:
  fc_some A P c <=> ?x. A c x /\ P c x
End

Definition fc_every_def:
  fc_every A P c <=> !x. A c x ==> P c x
End

Definition fc_weaken_def:
  fc_weaken Q c x = Q c
End

Definition fc_entails_def:
  fc_entails A P R <=> !c x. A c x /\ P c x ==> R c x
End

Theorem fc_quantifier_adjunctions:
  ((!c. fc_some A P c ==> Q c) <=> fc_entails A P (fc_weaken Q)) /\
  (fc_entails A (fc_weaken Q) P <=> (!c. Q c ==> fc_every A P c))
Proof
  simp[fc_some_def,fc_every_def,fc_entails_def,fc_weaken_def] >> metis_tac[]
QED

Theorem fc_substituted_quantifiers:
  fc_some (fam_reindex f A) (fam_reindex f P) = fam_reindex f (fc_some A P) /\
  fc_every (fam_reindex f A) (fam_reindex f P) = fam_reindex f (fc_every A P)
Proof
  simp[fc_some_def,fc_every_def,fam_reindex_def,FUN_EQ_THM]
QED

(* Necessity of a lift is witnessed by an actual missing element:
   its singleton for existential quantification and the image of
   the resident square for universal quantification. *)
Theorem fc_some_exact_base_change:
  fc_typed A B f g ==>
   ((!P d. fc_some B (λe y. P (f e) (g e y)) d <=> fc_some A P (f d)) <=>
    fc_onto A B f g)
Proof
  rw[fc_typed_def,fc_onto_def,fc_some_def] >> eq_tac
  >- (rpt strip_tac >>
      first_x_assum (qspecl_then [`λc v. v = x`,`d`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem fc_every_exact_base_change:
  fc_typed A B f g ==>
   ((!P d. fc_every B (λe y. P (f e) (g e y)) d <=> fc_every A P (f d)) <=>
    fc_onto A B f g)
Proof
  rw[fc_typed_def,fc_onto_def,fc_every_def] >> eq_tac
  >- (rpt strip_tac >>
      first_x_assum (qspecl_then [`λc v. ?y. B d y /\ g d y = v`,`d`] mp_tac) >>
      simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* A directed inclusion old ⊆ new leaves exact obligations for an
   individual predicate, even if the new fiber contains several births. *)
Theorem fc_growth_residual:
  (!c x. old c x ==> new c x) ==>
   ((fc_every new P c <=>
      fc_every old P c /\ fc_every (λc x. new c x /\ ~old c x) P c) /\
    (fc_some new P c <=>
      fc_some old P c \/ fc_some (λc x. new c x /\ ~old c x) P c))
Proof
  simp[fc_some_def,fc_every_def] >> metis_tac[]
QED

(* A dependent sum with a witness e at the point x. The comparison
   map preserves e. It is an equivalence exactly for unique lifts;
   preserving all propositional existential/universal quantifiers
   only asks for a lift. The evidence carrier may be arbitrary. *)
Definition fc_sigma_space_def:
  fc_sigma_space A R c = fam_sigma A (λp e. R (FST p) (SND p) e) c
End

Definition fc_witness_map_def:
  fc_witness_map g d p = (g d (FST p),SND p)
End

Theorem fc_sigma_witness_comparison:
  fc_cartesian A B f g ==>
    BIJ (fc_witness_map g d)
        (fc_sigma_space B (λd y e. R (f d) (g d y) e) d)
        (fc_sigma_space A R (f d))
Proof
  simp[fc_cartesian_def,fc_typed_def,EXISTS_UNIQUE_THM,BIJ_DEF,INJ_DEF,SURJ_DEF,
       fc_sigma_space_def,fam_sigma_def,IN_DEF,fc_witness_map_def,FORALL_PROD,EXISTS_PROD] >>
  metis_tac[]
QED

Theorem fc_witness_comparison_characterizes_cartesian:
  (!d. BIJ (fc_witness_map g d)
         (fc_sigma_space B (λd y (e:unit). T) d)
         (fc_sigma_space A (λc x (e:unit). T) (f d))) <=>
  fc_cartesian A B f g
Proof
  simp[fc_cartesian_def,fc_typed_def,EXISTS_UNIQUE_THM,BIJ_DEF,INJ_DEF,SURJ_DEF,
       fc_sigma_space_def,fam_sigma_def,IN_DEF,fc_witness_map_def,FORALL_PROD,EXISTS_PROD] >>
  metis_tac[]
QED

(* The adjoint triple at the level of typed maps of families. The base
   context G restricts substitutions. Maps agree extensionally on the
   arguments their source admits; stored Π-values themselves have no
   extra behavior off their domain (residentFamilies' option profile). *)
Definition fc_hom_def:
  fc_hom G X Y h <=> !c u. G c /\ X c u ==> Y c (h c u)
End

Definition fc_hom_eq_def:
  fc_hom_eq G X h k <=> !c u. G c /\ X c u ==> h c u = k c u
End

Definition fc_sigma_out_def:
  fc_sigma_out h p y = h (FST p) (SND p,y)
End

Definition fc_sigma_in_def:
  fc_sigma_in h c v = h (c,FST v) (SND v)
End

Theorem fc_sigma_term_adjunction:
  (fc_hom G (fam_sigma A B) X h <=>
   fc_hom (fam_ctx_ext G A) B (fam_reindex FST X) (fc_sigma_out h)) /\
  (fc_hom (fam_ctx_ext G A) B (fam_reindex FST X) k <=>
   fc_hom G (fam_sigma A B) X (fc_sigma_in k)) /\
  fc_sigma_in (fc_sigma_out h) = h /\ fc_sigma_out (fc_sigma_in k) = k
Proof
  simp[fc_hom_def,fam_sigma_def,fc_sigma_out_def,fc_sigma_in_def,fam_ctx_ext_def,
       fam_reindex_def,FORALL_PROD,FUN_EQ_THM,CONJ_ASSOC]
QED

Definition fc_pi_in_def:
  fc_pi_in A h c u x = if A c x then SOME (h (c,x) u) else NONE
End

Definition fc_pi_out_def:
  fc_pi_out k p u = THE (k (FST p) u (SND p))
End

Theorem fc_pi_term_adjunction:
  (fc_hom (fam_ctx_ext G A) (fam_reindex FST X) B h <=>
   fc_hom G X (fam_pi A B) (fc_pi_in A h)) /\
  (fc_hom G X (fam_pi A B) k ==>
   fc_hom (fam_ctx_ext G A) (fam_reindex FST X) B (fc_pi_out k)) /\
  fc_hom_eq (fam_ctx_ext G A) (fam_reindex FST X) (fc_pi_out (fc_pi_in A h)) h /\
  (fc_hom G X (fam_pi A B) k ==> fc_hom_eq G X (fc_pi_in A (fc_pi_out k)) k)
Proof
  simp[fc_hom_def,fc_hom_eq_def,fc_pi_in_def,fc_pi_out_def,fam_ctx_ext_def,
       fam_reindex_def,fam_pi_def,FORALL_PROD,FUN_EQ_THM] >>
  rw[] >> metis_tac[THE_DEF]
QED

Theorem fc_hom_adjunction_naturality:
  fc_sigma_in (λp b. v (FST p) (h p (u p b))) =
    (λc z. v c (fc_sigma_in h c (FST z,u (c,FST z) (SND z)))) /\
  fc_pi_in A (λp w. v' p (k p (u' (FST p) w))) =
    (λc w x. OPTION_MAP (v' (c,x)) (fc_pi_in A k c (u' c w) x))
Proof
  simp[FUN_EQ_THM,fc_sigma_in_def,fc_pi_in_def] >> rw[]
QED

(* Forgetting the membership witness in a dependent pair gives the
   existential predicate. An element of Π supplies a witness at every
   input. The program-building converse uses an actual section, as in
   fam_constructive_choice, so no global selection is needed to run it. *)
Theorem fc_inhabited_sigma:
  (?p. fam_sigma A B c p) <=> fc_some A (λc x. ?v. B (c,x) v) c
Proof
  simp[fam_sigma_def,fc_some_def,EXISTS_PROD] >> metis_tac[]
QED

Theorem fc_inhabited_pi:
  fam_pi A B c p ==> fc_every A (λc x. ?v. B (c,x) v) c
Proof
  simp[fam_pi_def,fc_every_def] >> metis_tac[]
QED

(* The finite executable profile is an instance. A point in this fiber
   is the event's whole contract, including ordered accepted values. *)
Theorem fc_receipt_profile:
  fc_every (λrows row. MEM row rows) (λrows row. MEM w (SND row)) rows <=>
  common_value rows w
Proof
  simp[fc_every_def,common_value_exact,FORALL_PROD]
QED

Theorem fc_repair_restricts_to_debt:
  fc_every (λrs row. MEM row rs) (λrs row. MEM w (SND row)) archive ==>
   (fc_every (λrs row. MEM row rs) (λrs row. MEM w (SND row)) target <=>
    fc_every (λrs row. MEM row rs) (λrs row. MEM w (SND row))
      (transport_debt archive target))
Proof
  simp[fc_receipt_profile,fixed_witness_repair]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "fiberComprehension");
