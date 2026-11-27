Theory cellPresentationExample
Ancestors
  groupoidCellInterpretation receiptCells witnessHole commonWitness higherTransport fiberTwoCells list

(* The path generator exchanges two channel names by conjugation. Either
   generator of dimension two witnesses the same change of names. Their
   difference records which archived derivation a resident carries. *)
Definition receipt_presentation_def:
  receipt_presentation =
    <| fibers := (\(cut:unit). frame_groupoid) ;
       from_obj := (\(edge:unit). ()) ; to_obj := (\(edge:unit). ()) ;
       forwards := (\edge. renamed_functor) ; backwards := (\edge. renamed_functor) ;
       face_left := (\(phase:bool). HId ()) ; face_right := (\phase. HEdge ()) ;
       declared := (\phase. T) ; generator := source_cell |>
End

Theorem receipt_renaming_involutive:
  ff_after renamed_functor renamed_functor = ff_identity
Proof
  simp[DB.fetch "fiberTwoCells" "fiber_functor_component_equality",ff_identity_def,
       ff_after_def,renamed_functor_def,relabel_frame_def,frame_then_def,
       DB.fetch "receiptCells" "receipt_frame_component_equality",ab_frame_def,FUN_EQ_THM]
QED

Theorem receipt_presentation_laws:
  presentation_laws receipt_presentation
Proof
  simp[receipt_presentation_def,presentation_laws_def,edge_laws_def,
       frame_groupoid_laws,rename_is_functor,receipt_renaming_involutive,
       gpath_def,start_at_def,end_at_def,FORALL_BOOL,parallel_source_cells]
QED

(* Walk out along one natural isomorphism and back along the other. This
   gives an automorphism of the identity transport at the original cut. *)
Definition origin_loop_def:
  origin_loop = (HV (HBase F) (HSym (HBase T)) : (unit,unit,bool) hcell)
End

Theorem origin_loop_boundary:
  presented receipt_presentation origin_loop /\
  left_path receipt_presentation origin_loop = HId () /\
  right_path receipt_presentation origin_loop = HId () /\
  presented receipt_presentation (HRefl (HId ()))
Proof
  simp[receipt_presentation_def,origin_loop_def,presented_def,left_path_def,right_path_def,
       hcell_ok_def,hparallel_def,hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Theorem origin_loop_interpreted:
  interprets_cell receipt_presentation origin_loop
Proof
  metis_tac[cell_interpretation_sound,receipt_presentation_laws,origin_loop_boundary]
QED

Theorem closed_loop_selects_other_origin:
  frame_action (gcell receipt_presentation origin_loop ()) (slot,bit) = (slot,~bit) /\
  frame_action (gcell receipt_presentation (HRefl (HId ())) ()) (slot,bit) = (slot,bit)
Proof
  simp[origin_loop_def,gcell_def,receipt_presentation_def,end_at_def,gpath_def,
       cf_vert_def,cf_inv_def,cf_unit_def,frame_groupoid_def,source_cell_def,
       frame_action_def,frame_then_def,frame_back_def,ab_frame_def,no_change_def]
QED

(* A continuation consuming an entire checked receipt may see this loop.
   The exact descent criterion applies to arbitrary observation functions. *)
Theorem continuation_descends_iff_origins_agree:
  (!slot bit. observe (choose_derivation table
       (frame_action (gcell receipt_presentation origin_loop ()) (slot,bit))) =
       observe (table slot bit)) <=>
  (!slot. observe (table slot F) = observe (table slot T))
Proof
  simp[closed_loop_selects_other_origin,choose_derivation_def,FORALL_BOOL] >>
  metis_tac[]
QED

Theorem twice_around_restores_every_pointer:
  frame_action (gcell receipt_presentation (HV origin_loop origin_loop) ()) (slot,bit) =
    (slot,bit)
Proof
  `!p. end_at receipt_presentation p = frame_groupoid`
    by simp[end_at_def,receipt_presentation_def] >>
  simp[gcell_def,cf_vert_def,frame_groupoid_def,frame_acts,closed_loop_selects_other_origin]
QED

Theorem checked_run_changes_origin_at_same_cut:
  let s = [100n;2]; cs = [(11n,[17n;23]);(12,[23;31])] in
  let serve = (\c. let p = choose_derivation paired_proof
         (frame_action (gcell receipt_presentation c ()) (ChanB,F)) in
       return_guard replay_frame ([1],s,cs) (s,cs) ([1],s,cs) 23 p) in
  read_guard (s,cs) (serve (HRefl (HId ()))) = SOME 23 /\
  read_guard (s,cs) (serve origin_loop) = SOME 23 /\
  serve (HRefl (HId ())) <> serve origin_loop
Proof
  simp[LET_THM,closed_loop_selects_other_origin] >> EVAL_TAC
QED

(* Directed growth asks for one index per added row and retains the shape
   of the existing proof. Unlike the closed loop it has an applicability
   condition. The old row indices and the FrameFrom history are reused. *)
Definition grow_derivation_def:
  grow_derivation ks (FrameLeaf s old) = FrameLeaf s (old ++ ks) /\
  grow_derivation ks (FrameFrom s p) = FrameFrom s (grow_derivation ks p)
End

Theorem valid_picks_extend:
  !old rows. valid_picks w old rows ==>
    (valid_picks w (old ++ ks) (rows ++ added) <=> valid_picks w ks added)
Proof
  Induct >> Cases_on `rows` >> simp[valid_picks_def]
QED

Theorem growing_preserves_exactly_checked_origins:
  !p s rows. replay_frame (s,rows) w p ==>
    (replay_frame (s,rows ++ added) w (grow_derivation ks p) <=>
       valid_picks w ks added)
Proof
  Induct >> rw[replay_frame_def,grow_derivation_def] >>
  metis_tac[valid_picks_extend]
QED

Theorem growth_composes_on_derivations:
  !p. grow_derivation js (grow_derivation ks p) = grow_derivation (ks ++ js) p
Proof
  Induct >> simp[grow_derivation_def,APPEND_ASSOC]
QED

Theorem growth_preserves_provenance_distinctions:
  !p q. (grow_derivation ks p = grow_derivation ks q) <=> p = q
Proof
  Induct >> Cases_on `q` >> simp[grow_derivation_def,APPEND_11]
QED

Definition proof_row_count_def:
  proof_row_count (FrameLeaf s picks) = LENGTH picks /\
  proof_row_count (FrameFrom s p) = proof_row_count p
End

Theorem replay_requires_all_rows:
  !p cut rows. replay_frame (cut,rows) w p ==> proof_row_count p = LENGTH rows
Proof
  `!picks rows. valid_picks w picks rows ==> LENGTH picks = LENGTH rows` by
    (Induct >> Cases_on `rows` >> simp[valid_picks_def]) >>
  Induct >> simp[replay_frame_def,proof_row_count_def] >> metis_tac[]
QED

Theorem original_derivation_refused_on_strict_growth:
  replay_frame (cut,rows) w p /\ added <> [] ==>
    ~replay_frame (cut,rows ++ added) w p
Proof
  strip_tac >> strip_tac >>
  `LENGTH (rows ++ added) = LENGTH rows` by metis_tac[replay_requires_all_rows] >>
  Cases_on `added` >> fs[]
QED

Theorem origin_loop_commutes_with_growth:
  !slot bit.
    grow_derivation ks (choose_derivation table
      (frame_action (gcell receipt_presentation origin_loop ()) (slot,bit))) =
      choose_derivation (\s b. grow_derivation ks (table s b))
      (frame_action (gcell receipt_presentation origin_loop ()) (slot,bit))
Proof
  simp[closed_loop_selects_other_origin,choose_derivation_def]
QED

Theorem fresh_indices_exist:
  !rows. (?ks. valid_picks w ks rows) <=> common_value rows w
Proof
  Induct >- (simp[common_value_def] >> qexists_tac `[]` >> simp[valid_picks_def]) >>
  gen_tac >> eq_tac >> strip_tac
  >- metis_tac[valid_picks_sound] >>
  fs[common_value_def,MEM_EL] >>
  qexists_tac `n::ks` >> gvs[valid_picks_def]
QED

Theorem new_fiber_obligations_after_origin_loop:
  (!s b. replay_frame (cut,rows) w (table s b)) ==>
  ((?ks. !slot bit.
      replay_frame (cut,rows ++ added) w
        (grow_derivation ks (choose_derivation table
          (frame_action (gcell receipt_presentation origin_loop ()) (slot,bit))))) <=>
    common_value added w)
Proof
  strip_tac >>
  simp[closed_loop_selects_other_origin,choose_derivation_def,
       growing_preserves_exactly_checked_origins,fresh_indices_exist]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "cellPresentationExample");
