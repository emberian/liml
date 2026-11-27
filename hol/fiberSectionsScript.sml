Theory fiberSections
Ancestors
  liveVat portView carryAlgebra pair pred_set fiberComprehension residentFamilies

(* X and Y are admissible base points. A and B are families of witnesses.
   Values of a total HOL representative outside its domain are immaterial. *)
Definition section_cover_def:
  section_cover X Y p <=>
    (!y. Y y ==> X (p y)) /\ (!x. X x ==> ?y. Y y /\ p y = x)
End

Definition section_splitting_def:
  section_splitting X Y p l <=> !x. X x ==> Y (l x) /\ p (l x) = x
End

(* At each y the two encodings of the witness are inverses on their fibers.
   The encodings may be different at different lifts of the same x. *)
Definition section_chart_def:
  section_chart Y p A B dec enc <=>
    (!y a. Y y /\ A (p y) a ==> B y (enc y a) /\ dec y (enc y a) = a) /\
    (!y b. Y y /\ B y b ==> A (p y) (dec y b) /\ enc y (dec y b) = b)
End

Definition section_transition_def:
  section_transition dec enc y z b = enc z (dec y b)
End

Theorem section_transition_typed:
  section_chart Y p A B dec enc /\ Y y /\ Y z /\ p y = p z /\ B y b ==>
  B z (section_transition dec enc y z b)
Proof
  rw[section_chart_def,section_transition_def] >> metis_tac[]
QED

Theorem section_transition_refl:
  section_chart Y p A B dec enc /\ Y y /\ B y b ==>
  section_transition dec enc y y b = b
Proof
  simp[section_transition_def,section_chart_def] >> metis_tac[]
QED

Theorem section_transition_cocycle:
  section_chart Y p A B dec enc /\ Y y /\ Y z /\ Y t /\
  p y = p z /\ p z = p t /\ B y b ==>
  section_transition dec enc z t (section_transition dec enc y z b) =
  section_transition dec enc y t b
Proof
  simp[section_transition_def,section_chart_def] >> metis_tac[]
QED

Definition section_compatible_def:
  section_compatible Y p dec s <=>
    !y z. Y y /\ Y z /\ p y = p z ==> dec y (s y) = dec z (s z)
End

Theorem section_compatible_iff_transition:
  section_chart Y p A B dec enc /\ fam_section Y B s ==>
  (section_compatible Y p dec s <=>
   !y z. Y y /\ Y z /\ p y = p z ==> s z = section_transition dec enc y z (s y))
Proof
  simp[section_chart_def,fam_section_def,section_transition_def,section_compatible_def] >>
  metis_tac[]
QED

Definition section_glue_def:
  section_glue l dec s x = dec (l x) (s (l x))
End

Definition section_represents_def:
  section_represents X Y p A enc s g <=>
    fam_section X A g /\ (!y. Y y ==> s y = enc y (g (p y)))
End

(* With a supplied lift the new representative is an explicit program. *)
Theorem section_glue_split:
  section_splitting X Y p l /\ (!y. Y y ==> X (p y)) /\
  section_chart Y p A B dec enc /\ fam_section Y B s /\ section_compatible Y p dec s ==>
  section_represents X Y p A enc s (section_glue l dec s)
Proof
  simp[section_splitting_def,section_chart_def,fam_section_def,section_compatible_def,
       section_represents_def,section_glue_def] >> metis_tac[]
QED

Theorem section_represented_compatible:
  (!y. Y y ==> X (p y)) /\ section_chart Y p A B dec enc /\
  section_represents X Y p A enc s g ==> section_compatible Y p dec s
Proof
  simp[section_chart_def,section_represents_def,section_compatible_def,fam_section_def] >>
  metis_tac[]
QED

Theorem section_cover_has_splitting:
  section_cover X Y p ==> ?l. section_splitting X Y p l
Proof
  rw[section_cover_def] >> qexists_tac `\x. @y. Y y /\ p y = x` >>
  rw[section_splitting_def] >> metis_tac[SELECT_AX]
QED

Theorem section_descent_iff:
  section_cover X Y p /\ section_chart Y p A B dec enc /\ fam_section Y B s ==>
  ((?g. section_represents X Y p A enc s g) <=> section_compatible Y p dec s)
Proof
  strip_tac >>
  `!y. Y y ==> X (p y)` by fs[section_cover_def] >>
  eq_tac >- metis_tac[section_represented_compatible] >>
  strip_tac >>
  `?l. section_splitting X Y p l` by metis_tac[section_cover_has_splitting] >>
  qexists_tac `section_glue l dec s` >> metis_tac[section_glue_split]
QED

Theorem section_descent_unique_on_base:
  section_cover X Y p /\ section_chart Y p A B dec enc /\
  section_represents X Y p A enc s g /\ section_represents X Y p A enc s h ==>
  !x. X x ==> g x = h x
Proof
  simp[section_cover_def,section_chart_def,section_represents_def,fam_section_def] >>
  metis_tac[]
QED

Theorem section_glue_independent_of_split:
  section_splitting X Y p l /\ section_splitting X Y p k /\ section_compatible Y p dec s ==>
  !x. X x ==> section_glue l dec s x = section_glue k dec s x
Proof
  simp[section_splitting_def,section_compatible_def,section_glue_def] >> metis_tac[]
QED

(* In the actual Grow address convention there are two lifts of Old Lhs
   and one of Old Rhs. Swapping the two lifts fixes every old point. *)
Definition section_swap_lifts_def:
  section_swap_lifts Arrival = Old Lhs /\
  section_swap_lifts (Old Lhs) = Arrival /\
  section_swap_lifts (Old Rhs) = Old Rhs
End

Theorem section_swap_lifts_over:
  !a. pull Grow (section_swap_lifts a) = pull Grow a /\
      section_swap_lifts (section_swap_lifts a) = a
Proof
  Cases >> simp[section_swap_lifts_def,pull_def] >>
  Cases_on `s` >> simp[section_swap_lifts_def,pull_def]
QED

Theorem section_growth_has_ordinary_choice:
  fam_section (\p. T) (\p a. pull Grow a = Old p) Old
Proof
  simp[fam_section_def,pull_def]
QED

Theorem section_left_lifts_move:
  !a. pull Grow a = Old Lhs ==> section_swap_lifts a <> a
Proof
  Cases >> simp[section_swap_lifts_def,pull_def] >>
  Cases_on `s` >> simp[section_swap_lifts_def,pull_def]
QED

(* Equivariance for the base identity means that transport along the fiber
   symmetry must fix the chosen witness at every base point. *)
Theorem section_no_invariant_growth_choice:
  ~?s. fam_section (\p. T) (\p a. pull Grow a = Old p) s /\
       !p. section_swap_lifts (s p) = s p
Proof
  simp[fam_section_def] >> metis_tac[section_left_lifts_move]
QED

Theorem section_old_question_quantifiers_survive:
  !p P. ((?a. pull Grow a = Old p /\ P (pull Grow a)) <=> P (Old p)) /\
        ((!a. pull Grow a = Old p ==> P (pull Grow a)) <=> P (Old p))
Proof
  metis_tac[pull_def]
QED

(* A dependent product lives in functions whose domain is exactly the index
   fiber. Its NONE extension makes equality of these records extensional even
   for an empty index fiber. fam x may be a different witness type at each x. *)
Definition section_pi_def:
  section_pi X fam = fam_pi (λu:unit. X) (λp. fam (SND p)) ()
End

Theorem section_pi_cases:
  section_pi X fam s <=>
    (!x. X x ==> ?v. s x = SOME v /\ fam x v) /\
    (!x. ~X x ==> s x = NONE)
Proof
  simp[section_pi_def,fam_pi_def] >> metis_tac[]
QED

Theorem section_pi_at_context:
  !fam. fam_pi A fam c = section_pi (A c) (λx. fam (c,x))
Proof
  simp[section_pi_def,fam_pi_def,FUN_EQ_THM]
QED

Definition section_pull_pi_def:
  section_pull_pi Y p s y = if Y y then s (p y) else NONE
End

Definition section_iso_def:
  section_iso X Y p l <=>
    (!y. Y y ==> X (p y) /\ l (p y) = y) /\
    (!x. X x ==> Y (l x) /\ p (l x) = x)
End

Theorem section_pull_pi_typed:
  (!y. Y y ==> X (p y)) /\ section_pi X fam s ==>
  section_pi Y (\y. fam (p y)) (section_pull_pi Y p s)
Proof
  simp[section_pi_cases,section_pull_pi_def] >> metis_tac[]
QED

Theorem section_lift_pi_typed:
  section_iso X Y p l /\ section_pi Y (\y. fam (p y)) t ==>
  section_pi X fam (section_pull_pi X l t)
Proof
  simp[section_pi_cases,section_pull_pi_def,section_iso_def] >> metis_tac[]
QED

Theorem section_pi_inverse_left:
  section_iso X Y p l /\ section_pi X fam s ==>
  section_pull_pi X l (section_pull_pi Y p s) = s
Proof
  rw[section_iso_def,section_pi_cases,FUN_EQ_THM,section_pull_pi_def] >> metis_tac[]
QED

Theorem section_pi_inverse_right:
  section_iso X Y p l /\ section_pi Y V s ==>
  section_pull_pi Y p (section_pull_pi X l s) = s
Proof
  rw[section_iso_def,section_pi_cases,FUN_EQ_THM,section_pull_pi_def] >> metis_tac[]
QED

Theorem section_pi_cartesian_base_change:
  section_iso X Y p l ==>
  BIJ (section_pull_pi Y p) (section_pi X fam) (section_pi Y (\y. fam (p y)))
Proof
  strip_tac >> simp[BIJ_IFF_INV,SPECIFICATION] >>
  conj_tac >- metis_tac[section_pull_pi_typed,section_iso_def] >>
  qexists_tac `section_pull_pi X l` >>
  metis_tac[section_pi_inverse_left,section_pi_inverse_right,section_lift_pi_typed]
QED

Theorem section_pi_composition:
  (!y. Z y ==> Y (q y)) ==>
  section_pull_pi Z q (section_pull_pi Y p s) = section_pull_pi Z (p o q) s
Proof
  rw[FUN_EQ_THM,section_pull_pi_def] >> metis_tac[]
QED

(* Testing all proof-relevant two-valued sections detects exactly the missing
   injectivity that all proposition-valued quantifier tests fail to detect. *)
Theorem section_full_boolean_iff_injective:
  (!s:'a -> bool. ?g. !y. Y y ==> g (p y) = s y) <=>
  (!y z. Y y /\ Y z /\ p y = p z ==> y = z)
Proof
  simp[observation_factorization] >> eq_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!s x y. _`
        (qspecl_then [`\u. u = y`,`y`,`z`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

(* The predicate test and the ability to descend *every* two-valued
   assignment jointly characterize genuine cartesian base change. *)
Theorem section_truth_and_boolean_descent:
  fc_typed A B f g ==>
  (fc_cartesian A B f g <=>
   (!P d. fc_every B (λe y. P (f e) (g e y)) d <=> fc_every A P (f d)) /\
   (!d. !s:'y -> bool. ?h. !y. B d y ==> h (g d y) = s y))
Proof
  strip_tac >> asm_simp_tac std_ss [fc_every_exact_base_change,section_full_boolean_iff_injective] >>
  fs[fc_cartesian_def,fc_typed_def,fc_onto_def,EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Theorem section_iso_from_cartesian:
  fc_cartesian A B f g ==> ?l. section_iso (A (f d)) (B d) (g d) l
Proof
  strip_tac >>
  `section_cover (A (f d)) (B d) (g d)` by
    (fs[fc_cartesian_def,fc_typed_def,section_cover_def,EXISTS_UNIQUE_THM] >> metis_tac[]) >>
  `?l. section_splitting (A (f d)) (B d) (g d) l` by metis_tac[section_cover_has_splitting] >>
  qexists_tac `l` >>
  fs[section_iso_def,section_splitting_def,fc_cartesian_def,fc_typed_def,EXISTS_UNIQUE_THM] >>
  metis_tac[]
QED

Theorem section_pi_witness_base_change:
  fc_cartesian A B f g ==>
  BIJ (section_pull_pi (B d) (g d)) (fam_pi A fam (f d))
    (fam_pi B (fam_reindex (fc_lift f g) fam) d)
Proof
  strip_tac >> `?l. section_iso (A (f d)) (B d) (g d) l` by metis_tac[section_iso_from_cartesian] >>
  simp[section_pi_at_context,fam_reindex_def,fc_lift_def] >>
  qmatch_goalsub_abbrev_tac `section_pi (A (f d)) src` >>
  `(λy. fam (f d,g d y)) = (λy. src (g d y))` by simp[Abbr`src`] >>
  pop_assum SUBST1_TAC >>
  irule section_pi_cartesian_base_change >> metis_tac[]
QED

(* Two charts for the same two-valued proof type disagree on the local bit.
   Local witnesses alternate with the chart but glue to the single global F.
   Sending the very same bit in both charts makes descent fail. *)
Definition section_phase_def:
  section_phase y v = if y then ~v else v
End

Theorem section_phase_charts:
  section_chart (\y. T) (\y. ()) (\z a. T) (\y b. T) section_phase section_phase
Proof
  rw[section_chart_def,section_phase_def] >> rw[]
QED

Theorem section_phase_bit_example:
  section_represents (\z. T) (\y. T) (\y. ()) (\z a. T) section_phase
                     (\y. y) (\z. F) /\
  ~section_compatible (\y. T) (\y. ()) section_phase (\y. F)
Proof
  simp[section_represents_def,fam_section_def,section_phase_def,section_compatible_def] >>
  metis_tac[BOOL_CASES_AX]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "fiberSections");
