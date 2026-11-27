Theory structuralGroupoidCoherence
Ancestors
  groupoidCellInterpretation higherCoherence higherTransport fiberTwoCells

(* A structural derivation may have distinct syntactic faces. The functors
   they induce in a strict presentation agree, and the derivation acts by
   the identity arrow at each transported object. *)
Definition structural_action_def:
  structural_action m c <=>
    gpath m F (left_path m c) = gpath m F (right_path m c) /\
    gcell m c = cf_unit (end_at m (left_path m c)) (gpath m F (left_path m c))
End

Theorem identity_calculus[local]:
  g_laws D ==> D.gm (D.gi x) (D.gi x) = D.gi x /\ D.gr (D.gi x) = D.gi x
Proof
  strip_tac >>
  `D.gh x x (D.gi x)` by metis_tac[g_identity] >>
  `D.gh x x (D.gr (D.gi x)) /\ D.gm (D.gi x) (D.gr (D.gi x)) = D.gi x`
     by metis_tac[g_opposite] >>
  metis_tac[g_endpoint_units]
QED

Theorem inverse_unit[local]:
  g_laws D ==> cf_inv D (cf_unit D f) = cf_unit D f
Proof
  simp[FUN_EQ_THM,cf_inv_def,cf_unit_def,identity_calculus]
QED

Theorem vertical_unit[local]:
  g_laws D ==> cf_vert D (cf_unit D f) (cf_unit D f) = cf_unit D f
Proof
  simp[FUN_EQ_THM,cf_vert_def,cf_unit_def,identity_calculus]
QED

Theorem horizontal_unit[local]:
  g_laws E /\ ff_maps D E h ==>
  cf_horiz E f f h (cf_unit D f) (cf_unit E h) = cf_unit E (ff_after f h)
Proof
  simp[FUN_EQ_THM,cf_horiz_def,cf_unit_def,ff_after_def,ff_maps_def] >>
  rpt strip_tac >> asm_simp_tac bool_ss [identity_calculus]
QED

Theorem structural_sym[local]:
  presentation_laws m /\ presented m c /\ structural_action m c ==>
  structural_action m (HSym c)
Proof
  strip_tac >>
  `left_path m (HSym c) = right_path m c /\ right_path m (HSym c) = left_path m c`
    by simp[left_path_def,right_path_def,hface_def] >>
  `end_at m (left_path m c) = end_at m (right_path m c)` by metis_tac[presentation_boundaries] >>
  fs[structural_action_def,gcell_def] >> metis_tac[inverse_unit,family_groupoids]
QED

Theorem structural_vertical[local]:
  presentation_laws m /\ presented m c /\ right_path m c = left_path m d /\
  structural_action m c /\ structural_action m d ==> structural_action m (HV c d)
Proof
  strip_tac >>
  `left_path m (HV c d) = left_path m c /\ right_path m (HV c d) = right_path m d`
    by simp[left_path_def,right_path_def,hface_def] >>
  `end_at m (left_path m c) = end_at m (left_path m d)` by metis_tac[presentation_boundaries] >>
  fs[structural_action_def,gcell_def] >> metis_tac[vertical_unit,family_groupoids]
QED

Theorem path_end_sequence[local]:
  end_at m (HSeq p q) = end_at m q /\ end_at m (HInv p) = start_at m p /\
  end_at m (HId (hcod m.from_obj m.to_obj p)) = end_at m p
Proof
  simp[end_at_def,start_at_def,hcod_def,hdom_def,hend_def]
QED

Theorem structural_horizontal[local]:
  presentation_laws m /\ presented m d /\
  end_at m (left_path m c) = start_at m (left_path m d) /\
  structural_action m c /\ structural_action m d ==> structural_action m (HH c d)
Proof
  strip_tac >>
  `left_path m (HH c d) = HSeq (left_path m c) (left_path m d) /\
   right_path m (HH c d) = HSeq (right_path m c) (right_path m d)`
    by simp[left_path_def,right_path_def,hface_def] >>
  `ff_maps (start_at m (left_path m d)) (end_at m (left_path m d)) (gpath m F (left_path m d))`
    by metis_tac[cell_interpretation_sound,interprets_cell_def,cell_functors] >>
  fs[structural_action_def,gcell_def,path_end_sequence,gpath_def] >>
  metis_tac[horizontal_unit,family_groupoids]
QED

Theorem ff_identity_components[local]:
  cf_unit D ff_identity = D.gi
Proof
  simp[FUN_EQ_THM,cf_unit_def,ff_identity_def]
QED

Theorem structural_cell_acts_by_identities:
  !c. presentation_laws m /\ presented m c /\ hstructural c ==> structural_action m c
Proof
  Induct
  >- simp[hstructural_def]
  >- simp[structural_action_def,left_path_def,right_path_def,hface_def,gcell_def]
  >- (rpt strip_tac >> irule structural_sym >> fs[hstructural_def,presented_def,hcell_ok_def])
  >- (rpt strip_tac >> irule structural_vertical >>
      fs[hstructural_def,presented_def,left_path_def,right_path_def,hcell_ok_def])
  >- (rpt strip_tac >> irule structural_horizontal >>
      fs[hstructural_def,presented_def,left_path_def,start_at_def,end_at_def,hcell_ok_def])
  >- simp[structural_action_def,left_path_def,right_path_def,hface_def,gcell_def,gpath_def,
          path_end_sequence,functor_associator]
  >- simp[structural_action_def,left_path_def,right_path_def,hface_def,gcell_def,gpath_def,
          path_end_sequence,functor_unitors]
  >- simp[structural_action_def,left_path_def,right_path_def,hface_def,gcell_def,gpath_def,
          path_end_sequence,functor_unitors]
  >- (simp[structural_action_def,left_path_def,right_path_def,hface_def,gcell_def,gpath_def,
           path_end_sequence,presentation_laws_def,path_functor_inverse,ff_identity_components])
QED

Theorem structural_same_source_same_action:
  presentation_laws m /\ presented m c /\ presented m d /\ hstructural c /\ hstructural d /\
  left_path m c = left_path m d ==> gcell m c = gcell m d
Proof
  metis_tac[structural_cell_acts_by_identities,structural_action_def]
QED

Theorem groupoid_pentagon:
  presentation_laws m /\ hpath_ok m.from_obj m.to_obj (HSeq (HSeq (HSeq p q) r) s) ==>
  gcell m (hpent_long p q r s) = gcell m (hpent_short p q r s)
Proof
  strip_tac >> irule structural_same_source_same_action >>
  simp[structural_coherence_diagrams,presented_def,left_path_def] >>
  metis_tac[hpentagon_faces,hderives_def]
QED

Theorem groupoid_triangle:
  presentation_laws m /\ hpath_ok m.from_obj m.to_obj (HSeq p q) ==>
  gcell m (htri_long m.from_obj m.to_obj p q) = gcell m (HH (HRUnit p) (HRefl q))
Proof
  strip_tac >> irule structural_same_source_same_action >>
  simp[structural_coherence_diagrams,presented_def,left_path_def] >>
  metis_tac[htriangle_faces,hderives_def]
QED

Theorem structural_action_preserves_receipts:
  presentation_laws m /\ presented m c /\ hstructural c /\
  (end_at m (left_path m c)).gh z ((gpath m F (left_path m c)).fv x) r ==>
  receipt_shift (end_at m (left_path m c)) (gcell m c) x r = r
Proof
  strip_tac >>
  `structural_action m c` by metis_tac[structural_cell_acts_by_identities] >>
  fs[structural_action_def,receipt_shift_def,cf_unit_def] >>
  metis_tac[g_endpoint_units,family_groupoids]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "structuralGroupoidCoherence");
