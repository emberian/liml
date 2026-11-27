Theory receiptCells
Ancestors
  fiberTwoCells witnessHole commonWitness pair combin list

(* A frame labels three channels, each with two potentially different archived
   derivations of a claim. Its maps change the presentation. Whether a chosen
   derivation really proves a claim is checked separately by return_guard. *)
Datatype:
  channel = ChanA | ChanB | ChanC
End

Datatype:
  receipt_frame = <| rfwd : channel -> channel ; rback : channel -> channel ;
                     parity : bool |>
End

val receipt_frame_component_equality = DB.fetch "-" "receipt_frame_component_equality";

Definition frame_ok_def:
  frame_ok a <=> (!x. a.rback (a.rfwd x) = x) /\
                 (!x. a.rfwd (a.rback x) = x)
End

Definition no_change_def:
  no_change = <| rfwd := I ; rback := I ; parity := F |>
End

Definition frame_then_def:
  frame_then a b = <| rfwd := b.rfwd o a.rfwd ; rback := a.rback o b.rback ;
                      parity := (a.parity <> b.parity) |>
End

Definition frame_back_def:
  frame_back a = <| rfwd := a.rback ; rback := a.rfwd ; parity := a.parity |>
End

Definition frame_action_def:
  frame_action a (slot,bit) = (a.rfwd slot, bit <> a.parity)
End

Theorem admissible_frames:
  frame_ok no_change /\
  (!a b. frame_ok a /\ frame_ok b ==> frame_ok (frame_then a b)) /\
  (!a. frame_ok a ==> frame_ok (frame_back a))
Proof
  simp[frame_ok_def,no_change_def,frame_then_def,frame_back_def] >> metis_tac[]
QED

Theorem frame_associativity:
  frame_then (frame_then a b) c = frame_then a (frame_then b c)
Proof
  simp[frame_then_def,receipt_frame_component_equality,FUN_EQ_THM] >> metis_tac[]
QED

Theorem frame_units:
  frame_then no_change a = a /\ frame_then a no_change = a
Proof
  simp[frame_then_def,no_change_def,receipt_frame_component_equality,FUN_EQ_THM]
QED

Theorem frame_inverses:
  frame_ok a ==> frame_then (frame_back a) a = no_change /\
                 frame_then a (frame_back a) = no_change
Proof
  simp[frame_then_def,frame_back_def,no_change_def,frame_ok_def,
       receipt_frame_component_equality,FUN_EQ_THM] >> metis_tac[]
QED

Theorem frame_acts:
  frame_action no_change x = x /\
  frame_action (frame_then a b) x = frame_action b (frame_action a x)
Proof
  Cases_on `x` >> simp[frame_action_def,frame_then_def,no_change_def] >> metis_tac[]
QED

Definition rename_ab_def:
  rename_ab ChanA = ChanB /\ rename_ab ChanB = ChanA /\ rename_ab ChanC = ChanC
End

Definition rename_bc_def:
  rename_bc ChanB = ChanC /\ rename_bc ChanC = ChanB /\ rename_bc ChanA = ChanA
End

Definition ab_frame_def:
  ab_frame bit = <| rfwd := rename_ab ; rback := rename_ab ; parity := bit |>
End

Definition bc_frame_def:
  bc_frame = <| rfwd := rename_bc ; rback := rename_bc ; parity := F |>
End

Definition relabel_frame_def:
  relabel_frame a = frame_then (frame_then (ab_frame F) a) (ab_frame F)
End

Theorem renames_involutive[simp]:
  (!x. rename_ab (rename_ab x) = x) /\ (!x. rename_bc (rename_bc x) = x)
Proof
  conj_tac >> Cases >> simp[rename_ab_def,rename_bc_def]
QED

Theorem renames_valid[simp]:
  frame_ok (ab_frame bit) /\ frame_ok bc_frame
Proof
  simp[frame_ok_def,ab_frame_def,bc_frame_def]
QED

Theorem admissible_relabel:
  frame_ok a ==> frame_ok (relabel_frame a)
Proof
  rw[relabel_frame_def] >> metis_tac[admissible_frames,renames_valid]
QED

Theorem relabel_unit:
  relabel_frame no_change = no_change
Proof
  simp[relabel_frame_def,frame_then_def,ab_frame_def,no_change_def,
       receipt_frame_component_equality,FUN_EQ_THM]
QED

Theorem relabel_composite:
  relabel_frame (frame_then a b) = frame_then (relabel_frame a) (relabel_frame b)
Proof
  simp[relabel_frame_def,frame_then_def,ab_frame_def,
       receipt_frame_component_equality,FUN_EQ_THM]
QED

(* The central provenance choice commutes with every channel permutation;
   the A/B exchange itself does not, as channel C witnesses below. *)
Theorem relabel_natural:
  frame_then a (ab_frame bit) = frame_then (ab_frame bit) (relabel_frame a)
Proof
  simp[relabel_frame_def,frame_then_def,ab_frame_def,
       receipt_frame_component_equality,FUN_EQ_THM] >> metis_tac[]
QED

Theorem noncommuting_frames:
  frame_action (relabel_frame bc_frame) (ChanC,F) = (ChanA,F) /\
  frame_action bc_frame (ChanC,F) = (ChanB,F) /\
  relabel_frame bc_frame <> bc_frame
Proof
  conj_asm1_tac >- simp[frame_action_def,relabel_frame_def,frame_then_def,
    ab_frame_def,bc_frame_def,rename_ab_def,rename_bc_def] >>
  conj_asm1_tac >- simp[frame_action_def,bc_frame_def,rename_bc_def] >>
  strip_tac >> gvs[]
QED

Definition choose_derivation_def:
  choose_derivation table (slot,bit) = table slot bit
End

(* Exact quotient boundary. Channel observers can forget a choice of
   presentation exactly when they give both available receipts the same
   interpretation. Inspecting the source proof may violate that condition. *)
Theorem descent_under_parallel_frames:
  (!slot bit.
     observe (choose_derivation table (frame_action (ab_frame F) (slot,bit))) =
     observe (choose_derivation table (frame_action (ab_frame T) (slot,bit)))) <=>
  (!slot. observe (table slot F) = observe (table slot T))
Proof
  simp[choose_derivation_def,frame_action_def,ab_frame_def] >>
  eq_tac >> strip_tac
  >- (gen_tac >> first_x_assum (qspecl_then [`rename_ab slot`,`F`] mp_tac) >> simp[]) >>
  gen_tac >> Cases >> simp[]
QED

Theorem observation_with_origin:
  table ChanB F <> table ChanB T ==>
    choose_derivation table (frame_action (ab_frame F) (ChanA,F)) <>
    choose_derivation table (frame_action (ab_frame T) (ChanA,F))
Proof
  simp[choose_derivation_def,frame_action_def,ab_frame_def,rename_ab_def]
QED

(* Every slot has a provenance pointer. A pointer chosen once for every slot
   cannot commute with both parallel receipts for the same relabeling. *)
Theorem no_equivariant_origin_choice:
  ~?choose. !slot phase.
    frame_action (ab_frame phase) (slot,choose slot) =
      (rename_ab slot,choose (rename_ab slot))
Proof
  strip_tac >>
  first_x_assum (qspecl_then [`ChanC`,`T`] mp_tac) >>
  Cases_on `choose ChanC` >> simp[frame_action_def,ab_frame_def,rename_ab_def]
QED

(* Replay is the custodian's real interface. Pointing at the other archived
   donor commutes with reading the binding only after both donors have
   separately been checked at this scope. *)
Theorem same_guarded_value_distinct_proofs:
  common_decision scope scope cases w = 0 /\
  replay (scope,cases) w (table ChanB F) /\
  replay (scope,cases) w (table ChanB T) /\ table ChanB F <> table ChanB T ==>
  let check = (\bit.
      let p = choose_derivation table (frame_action (ab_frame bit) (ChanA,F)) in
      return_guard replay (ticket,scope,cases) (scope,cases) (ticket,scope,cases) w p) in
    read_guard (scope,cases) (check F) = SOME w /\
    read_guard (scope,cases) (check T) = SOME w /\ check F <> check T
Proof
  simp[LET_THM,choose_derivation_def,frame_action_def,ab_frame_def,rename_ab_def,
       return_guard_def,read_guard_def]
QED

(* A small replay language for exact-row clock changes. A leaf carries the
   actual alternative selected in each row. A frame change retains all rows
   and checks its source derivation at its previous scope. This is a model
   of the finite rules, independent of the Candle encoding and custodian. *)
Datatype:
  frame_proof = FrameLeaf (num list) (num list) | FrameFrom (num list) frame_proof
End

Definition valid_picks_def:
  valid_picks (w:num) [] (cs:(num # num list) list) = (cs = []) /\
  valid_picks w (k::ks) [] = F /\
  valid_picks w (k::ks) (row::rows) =
    (k < LENGTH (SND row) /\ EL k (SND row) = w /\ valid_picks w ks rows)
End

Definition replay_frame_def:
  replay_frame (s,cs) w (FrameLeaf recorded ks) =
    (s = recorded /\ cs <> [] /\ valid_picks w ks cs) /\
  replay_frame (s,cs) w (FrameFrom prior k) = replay_frame (prior,cs) w k
End

Theorem valid_picks_sound:
  !ks cs. valid_picks w ks cs ==> common_value cs w
Proof
  Induct >> Cases_on `cs` >> simp[valid_picks_def,common_value_def] >>
  metis_tac[MEM_EL,common_value_def]
QED

Theorem replay_checked_rows:
  !p s cs. replay_frame (s,cs) w p ==> cs <> [] /\ common_value cs w
Proof
  Induct >> simp[replay_frame_def] >> metis_tac[valid_picks_sound]
QED

Theorem replay_frame_sound:
  replay_frame (s,cs) w p ==> common_decision s s cs w = 0
Proof
  strip_tac >> drule replay_checked_rows >> simp[common_decision_def]
QED

Definition paired_proof_def:
  paired_proof (slot:channel) bit =
    if bit then FrameFrom [100;1] (FrameLeaf [100;1] [1;0])
    else FrameLeaf [100;2] [1;0]
End

Theorem checked_parallel_receipts:
  let s = [100n;2] ; cs = [(11n,[17n;23]);(12,[23;31])] in
  let use = (\bit.
    let p = choose_derivation paired_proof (frame_action (ab_frame bit) (ChanA,F)) in
    return_guard replay_frame ([1],s,cs) (s,cs) ([1],s,cs) 23 p) in
    read_guard (s,cs) (use F) = SOME 23 /\ read_guard (s,cs) (use T) = SOME 23 /\
    use F <> use T
Proof
  EVAL_TAC
QED

(* Regard admissible frames as endomorphisms at one presentation. Natural
   isomorphisms now live in the same definitions used by the higher calculus. *)
Definition frame_groupoid_def:
  frame_groupoid =
    <| gh := (\(x:unit) (y:unit) a. frame_ok a) ; gi := (\x. no_change) ;
       gm := frame_then ; gr := frame_back |>
End

Definition renamed_functor_def:
  renamed_functor = <| fv := (I:unit -> unit) ; fa := (\x y. relabel_frame) |>
End

Definition source_cell_def:
  source_cell bit (x:unit) = ab_frame bit
End

Theorem frame_groupoid_laws:
  g_laws frame_groupoid
Proof
  simp[g_laws_def,frame_groupoid_def,frame_associativity,frame_units] >>
  metis_tac[admissible_frames,frame_inverses]
QED

Theorem rename_is_functor:
  ff_maps frame_groupoid frame_groupoid renamed_functor
Proof
  simp[ff_maps_def,frame_groupoid_def,renamed_functor_def,relabel_unit,relabel_composite,
       admissible_relabel]
QED

Theorem rename_changes_action_on_arrows:
  ff_identity.fa () () bc_frame <> renamed_functor.fa () () bc_frame /\
  ff_identity.fv () = renamed_functor.fv ()
Proof
  simp[ff_identity_def,renamed_functor_def,noncommuting_frames]
QED

Theorem parallel_source_cells:
  cell_between frame_groupoid frame_groupoid ff_identity renamed_functor (source_cell F) /\
  cell_between frame_groupoid frame_groupoid ff_identity renamed_functor (source_cell T) /\
  source_cell F <> source_cell T
Proof
  `!bit. cell_between frame_groupoid frame_groupoid ff_identity renamed_functor
            (source_cell bit)` by
    simp[cell_between_def,identity_functor,rename_is_functor,source_cell_def,renamed_functor_def,
         ff_identity_def,ff_maps_def,frame_groupoid_def,relabel_unit,relabel_composite,
         admissible_relabel,relabel_natural] >>
  simp[FUN_EQ_THM,source_cell_def,ab_frame_def,receipt_frame_component_equality]
QED

Theorem vertical_changes_of_source_act_on_receipts:
  receipt_shift frame_groupoid (source_cell bit) () no_change = ab_frame bit /\
  frame_action (receipt_shift frame_groupoid (source_cell bit) () r) x =
    frame_action (ab_frame bit) (frame_action r x)
Proof
  simp[receipt_shift_def,frame_groupoid_def,source_cell_def,frame_units,frame_acts]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "receiptCells");
