Theory groupoidCellInterpretation
Ancestors
  higherTransport fiberTwoCells

(* Fibers may have different sets of arrows. The common HOL presentation
   of their objects and arrows lets the interpreter return a total function.
   Boundary judgments restrict where a resulting component can be used. *)
Datatype:
  presentation_model = <|
    fibers : 'o -> ('v,'r) fiber_groupoid ;
    from_obj : 'e -> 'o ; to_obj : 'e -> 'o ;
    forwards : 'e -> ('v,'r,'v,'r) fiber_functor ;
    backwards : 'e -> ('v,'r,'v,'r) fiber_functor ;
    face_left : 's -> ('e,'o) hpath ; face_right : 's -> ('e,'o) hpath ;
    declared : 's -> bool ; generator : 's -> 'v -> 'r
  |>
End

Definition gpath_def:
  gpath m b (HId a) = ff_identity /\
  gpath m b (HEdge e) = (if b then m.backwards e else m.forwards e) /\
  gpath m b (HInv p) = gpath m (~b) p /\
  gpath m b (HSeq p q) =
    if b then ff_after (gpath m T q) (gpath m T p)
    else ff_after (gpath m F p) (gpath m F q)
End

Definition start_at_def:
  start_at m p = m.fibers (hdom m.from_obj m.to_obj p)
End

Definition end_at_def:
  end_at m p = m.fibers (hcod m.from_obj m.to_obj p)
End

Definition left_path_def:
  left_path m c = hface m.from_obj m.to_obj m.face_left m.face_right F c
End

Definition right_path_def:
  right_path m c = hface m.from_obj m.to_obj m.face_left m.face_right T c
End

Definition presented_def:
  presented m c = hcell_ok m.from_obj m.to_obj m.face_left m.face_right m.declared c
End

Definition edge_laws_def:
  edge_laws m <=>
    (!x. g_laws (m.fibers x)) /\
    (!e. ff_maps (m.fibers (m.from_obj e)) (m.fibers (m.to_obj e)) (m.forwards e) /\
         ff_maps (m.fibers (m.to_obj e)) (m.fibers (m.from_obj e)) (m.backwards e) /\
         ff_after (m.forwards e) (m.backwards e) = ff_identity /\
         ff_after (m.backwards e) (m.forwards e) = ff_identity)
End

Definition presentation_laws_def:
  presentation_laws m <=> edge_laws m /\
    (!s. m.declared s ==>
         cell_between (start_at m (m.face_left s)) (end_at m (m.face_left s))
           (gpath m F (m.face_left s)) (gpath m F (m.face_right s)) (m.generator s))
End

Theorem strict_inverse_composes:
  ff_after p p' = ff_identity /\ ff_after q q' = ff_identity ==>
    ff_after (ff_after p q) (ff_after q' p') = ff_identity
Proof
  strip_tac >>
  `ff_after (ff_after p q) (ff_after q' p') =
   ff_after p (ff_after (ff_after q q') p')` by simp[functor_associator] >>
  simp[functor_unitors]
QED

Theorem path_functor_inverse:
  !p. edge_laws m ==>
      ff_after (gpath m F p) (gpath m T p) = ff_identity /\
      ff_after (gpath m T p) (gpath m F p) = ff_identity
Proof
  Induct >> rw[gpath_def,edge_laws_def,functor_unitors] >>
  metis_tac[edge_laws_def,strict_inverse_composes]
QED

Theorem path_transports_groupoids:
  !p. edge_laws m /\ hpath_ok m.from_obj m.to_obj p ==>
   ff_maps (start_at m p) (end_at m p) (gpath m F p) /\
   ff_maps (end_at m p) (start_at m p) (gpath m T p)
Proof
  Induct >> simp[hpath_ok_def,gpath_def,start_at_def,end_at_def,hdom_def,hcod_def,hend_def] >>
  rpt strip_tac >> fs[hdom_def,hcod_def,start_at_def,end_at_def] >>
  metis_tac[edge_laws_def,identity_functor,compose_functors]
QED

Theorem presentation_boundaries:
  presented m c ==>
   start_at m (left_path m c) = start_at m (right_path m c) /\
   end_at m (left_path m c) = end_at m (right_path m c)
Proof
  simp[presented_def,left_path_def,right_path_def,start_at_def,end_at_def] >>
  metis_tac[hcell_parallel,hparallel_def]
QED

Definition gcell_def:
  gcell m (HBase s) = m.generator s /\
  gcell m (HRefl p) = cf_unit (end_at m p) (gpath m F p) /\
  gcell m (HSym c) = cf_inv (end_at m (left_path m c)) (gcell m c) /\
  gcell m (HV c d) = cf_vert (end_at m (left_path m c)) (gcell m c) (gcell m d) /\
  gcell m (HH c d) =
    cf_horiz (end_at m (left_path m d)) (gpath m F (left_path m c))
      (gpath m F (right_path m c)) (gpath m F (left_path m d)) (gcell m c) (gcell m d) /\
  gcell m (HAssoc p q r) =
    cf_unit (end_at m r) (gpath m F (HSeq p (HSeq q r))) /\
  gcell m (HLUnit p) = cf_unit (end_at m p) (gpath m F p) /\
  gcell m (HRUnit p) = cf_unit (end_at m p) (gpath m F p) /\
  gcell m (HCancel p) = (start_at m p).gi
End

Theorem family_groupoids:
  presentation_laws m ==> g_laws (start_at m p) /\ g_laws (end_at m q)
Proof
  simp[presentation_laws_def,edge_laws_def,start_at_def,end_at_def]
QED

Theorem admitted_path:
  presentation_laws m /\ hpath_ok m.from_obj m.to_obj p ==>
  ff_maps (start_at m p) (end_at m p) (gpath m F p)
Proof
  metis_tac[presentation_laws_def,path_transports_groupoids]
QED

Theorem path_boundary_computation[local]:
  start_at m (HId a) = m.fibers a /\ end_at m (HId a) = m.fibers a /\
  start_at m (HInv p) = end_at m p /\ end_at m (HInv p) = start_at m p /\
  start_at m (HSeq p q) = start_at m p /\ end_at m (HSeq p q) = end_at m q
Proof
  simp[start_at_def,end_at_def,hdom_def,hcod_def,hend_def]
QED

Definition interprets_cell_def:
  interprets_cell m c <=>
    cell_between (start_at m (left_path m c)) (end_at m (left_path m c))
       (gpath m F (left_path m c)) (gpath m F (right_path m c)) (gcell m c)
End

Theorem interpret_sym[local]:
  presentation_laws m /\ presented m c /\ interprets_cell m c ==>
  interprets_cell m (HSym c)
Proof
  strip_tac >>
  `start_at m (right_path m c) = start_at m (left_path m c) /\
   end_at m (right_path m c) = end_at m (left_path m c)`
     by metis_tac[presentation_boundaries] >>
  `left_path m (HSym c) = right_path m c /\ right_path m (HSym c) = left_path m c`
     by simp[left_path_def,right_path_def,hface_def] >>
  fs[interprets_cell_def,gcell_def] >> metis_tac[inverse_cell,family_groupoids]
QED

Theorem interpret_vert[local]:
  presentation_laws m /\ presented m c /\ presented m d /\
  right_path m c = left_path m d /\ interprets_cell m c /\ interprets_cell m d ==>
  interprets_cell m (HV c d)
Proof
  strip_tac >>
  `start_at m (left_path m c) = start_at m (left_path m d) /\
   end_at m (left_path m c) = end_at m (left_path m d)`
       by metis_tac[presentation_boundaries] >>
  `left_path m (HV c d) = left_path m c /\ right_path m (HV c d) = right_path m d`
       by simp[left_path_def,right_path_def,hface_def] >>
  fs[interprets_cell_def,gcell_def] >> metis_tac[vertical_cells,family_groupoids]
QED

Theorem interpret_horiz[local]:
  presentation_laws m /\ presented m c /\ presented m d /\
  end_at m (left_path m c) = start_at m (left_path m d) /\
  interprets_cell m c /\ interprets_cell m d ==> interprets_cell m (HH c d)
Proof
  strip_tac >>
  `left_path m (HH c d) = HSeq (left_path m c) (left_path m d) /\
   right_path m (HH c d) = HSeq (right_path m c) (right_path m d)`
     by simp[left_path_def,right_path_def,hface_def] >>
  fs[interprets_cell_def,gcell_def,path_boundary_computation,gpath_def] >>
  metis_tac[horizontal_cells,family_groupoids]
QED

Theorem unit_on_path[local]:
  presentation_laws m /\ hpath_ok m.from_obj m.to_obj p ==>
  cell_between (start_at m p) (end_at m p) (gpath m F p) (gpath m F p)
               (cf_unit (end_at m p) (gpath m F p))
Proof
  strip_tac >> irule unit_cell >> metis_tac[admitted_path,family_groupoids]
QED

Theorem interpret_assoc[local]:
  presentation_laws m /\ presented m (HAssoc p q r) ==> interprets_cell m (HAssoc p q r)
Proof
  simp[presented_def,hcell_ok_def] >> strip_tac >>
  drule_all (Q.INST [`p` |-> `HSeq (HSeq p q) r`] unit_on_path) >>
  simp[interprets_cell_def,left_path_def,right_path_def,hface_def,gcell_def,
       path_boundary_computation,gpath_def,functor_associator]
QED

Theorem interpret_refl[local]:
  presentation_laws m /\ presented m (HRefl p) ==> interprets_cell m (HRefl p)
Proof
  simp[presented_def,hcell_ok_def,interprets_cell_def,left_path_def,right_path_def,
       hface_def,gcell_def,unit_on_path]
QED

Theorem interpret_lunit[local]:
  presentation_laws m /\ presented m (HLUnit p) ==> interprets_cell m (HLUnit p)
Proof
  simp[presented_def,hcell_ok_def] >> strip_tac >> drule_all unit_on_path >>
  simp[interprets_cell_def,left_path_def,right_path_def,hface_def,gcell_def,
       path_boundary_computation,gpath_def,functor_unitors,start_at_def,hdom_def,hend_def]
QED

Theorem interpret_runit[local]:
  presentation_laws m /\ presented m (HRUnit p) ==> interprets_cell m (HRUnit p)
Proof
  simp[presented_def,hcell_ok_def] >> strip_tac >> drule_all unit_on_path >>
  simp[interprets_cell_def,left_path_def,right_path_def,hface_def,gcell_def,
       path_boundary_computation,gpath_def,functor_unitors,end_at_def,hcod_def,hend_def]
QED

Theorem unit_identity_components[local]:
  g_laws D ==> cell_between D D ff_identity ff_identity D.gi
Proof
  simp[cell_between_def,identity_functor,ff_identity_def] >>
  metis_tac[g_identity,g_endpoint_units]
QED

Theorem interpret_cancel[local]:
  presentation_laws m /\ presented m (HCancel p) ==> interprets_cell m (HCancel p)
Proof
  strip_tac >>
  `ff_after (gpath m F p) (gpath m T p) = ff_identity`
    by metis_tac[presentation_laws_def,path_functor_inverse] >>
  `cell_between (start_at m p) (start_at m p) ff_identity ff_identity (start_at m p).gi`
    by metis_tac[family_groupoids,unit_identity_components] >>
  fs[interprets_cell_def,left_path_def,right_path_def,hface_def,gcell_def,
     path_boundary_computation,gpath_def,start_at_def,end_at_def,hdom_def,hcod_def,hend_def]
QED

Theorem interpret_base[local]:
  presentation_laws m /\ presented m (HBase s) ==> interprets_cell m (HBase s)
Proof
  rw[presentation_laws_def,presented_def,interprets_cell_def,left_path_def,right_path_def,
     hface_def,hcell_ok_def,gcell_def]
QED

Theorem cell_interpretation_sound:
  !c. presentation_laws m /\ presented m c ==> interprets_cell m c
Proof
  Induct
  >- metis_tac[interpret_base]
  >- metis_tac[interpret_refl]
  >- (rpt strip_tac >> irule interpret_sym >> fs[presented_def,hcell_ok_def])
  >- (rpt strip_tac >> irule interpret_vert >>
      fs[presented_def,left_path_def,right_path_def,hcell_ok_def])
  >- (rpt strip_tac >> irule interpret_horiz >>
      fs[presented_def,left_path_def,right_path_def,start_at_def,end_at_def,hcell_ok_def])
  >- metis_tac[interpret_assoc]
  >- metis_tac[interpret_lunit]
  >- metis_tac[interpret_runit]
  >- metis_tac[interpret_cancel]
QED

(* A run's receipt keeps its starting address. It acquires the destination
   selected by the right face, and reversing this particular cell restores it. *)
Theorem interpreted_receipt_roundtrip:
  presentation_laws m /\ presented m c /\
  (end_at m (left_path m c)).gh origin ((gpath m F (left_path m c)).fv x) r ==>
  (end_at m (left_path m c)).gh origin ((gpath m F (right_path m c)).fv x)
    (receipt_shift (end_at m (left_path m c)) (gcell m c) x r) /\
  receipt_shift (end_at m (left_path m c)) (gcell m (HSym c)) x
    (receipt_shift (end_at m (left_path m c)) (gcell m c) x r) = r
Proof
  strip_tac >> simp[gcell_def] >>
  metis_tac[cell_interpretation_sound,interprets_cell_def,family_groupoids,
            receipt_changes_boundary,receipt_shift_roundtrip]
QED
