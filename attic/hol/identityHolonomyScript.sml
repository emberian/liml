Theory identityHolonomy
Ancestors
  groupoidIdentity receiptCells transportPolicy commonWitness list pair

(* A point over ((),p) is one of the two labelled slots carried there
   from the selected origin interface. The fibre really depends on p. *)
Definition slot_motive_def:
  slot_motive (x:unit) p v <=>
    v = frame_action p (ChanA,F) \/ v = frame_action p (ChanC,T)
End

Definition slot_action_def:
  slot_action (x:unit) (p:receipt_frame) (y:unit) (q:receipt_frame) k v =
    frame_action k v
End

Theorem slot_motive_is_displayed:
  based_motive frame_groupoid () slot_motive slot_action
Proof
  rw[based_motive_def,based_hom_def,slot_motive_def,slot_action_def,
     frame_groupoid_def,frame_acts] >> gvs[frame_acts]
QED

Theorem slot_J_computes:
  groupoid_J frame_groupoid () slot_action d () p = frame_action p d
Proof
  simp[groupoid_J_def,slot_action_def]
QED

Theorem two_loops_move_an_eligible_slot_differently:
  frame_groupoid.gh () () (ab_frame F) /\
  frame_groupoid.gh () () (ab_frame T) /\
  slot_motive () no_change (ChanA,F) /\
  groupoid_J frame_groupoid () slot_action (ChanA,F) () (ab_frame F) = (ChanB,F) /\
  groupoid_J frame_groupoid () slot_action (ChanA,F) () (ab_frame T) = (ChanB,T) /\
  slot_motive () (ab_frame F) (ChanB,F) /\ ~slot_motive () (ab_frame T) (ChanB,F)
Proof
  simp[slot_J_computes,frame_groupoid_def,slot_motive_def,frame_acts,
       frame_action_def,ab_frame_def,rename_ab_def,frame_ok_def]
QED

Theorem endpoint_only_J_is_impossible:
  ~?read. !p. frame_groupoid.gh () () p ==>
     groupoid_J frame_groupoid () slot_action (ChanA,F) () p = read ()
Proof
  strip_tac >>
  `(ChanB,F) = (ChanB,T)` by metis_tac[two_loops_move_an_eligible_slot_differently] >>
  fs[]
QED

(* Two derivations of the very same observed result. One handle selects a
   receipt the resident already held at the current scope. The other selects
   a transport whose source proof replayed at the previous scope. *)
Theorem J_selects_observably_different_derivations:
  let lookup = (\p. choose_derivation paired_proof
                     (groupoid_J frame_groupoid () slot_action (ChanA,F) () p)) in
  let cs = [(11n,[17n;23]);(12,[23;31])] ; s = [100n;2] in
    lookup (ab_frame F) <> lookup (ab_frame T) /\
    replay_frame (s,cs) 23 (lookup (ab_frame F)) /\
    replay_frame (s,cs) 23 (lookup (ab_frame T))
Proof
  EVAL_TAC
QED

(* A resident retrieves archived source evidence by handle. It may reuse
   only the rows the retrieved derivation checks at its source cut. *)
Definition checked_donor_rows_def:
  checked_donor_rows w ((s,rows),pf) =
    if replay_frame (s,rows) w pf then rows else []
End

Theorem donor_rows_are_checked:
  common_value (checked_donor_rows w archive) w
Proof
  PairCases_on `archive` >>
  rw[checked_donor_rows_def,common_value_def] >>
  metis_tac[replay_checked_rows,common_value_def]
QED

Definition restored_donors_def:
  restored_donors bank w p = checked_donor_rows w (choose_derivation bank
    (groupoid_J frame_groupoid () slot_action (ChanA,F) () p))
End

Theorem archived_offline_cases[local]:
  serviceable (\r. F) select donors rows <=>
  EVERY (\r. MEM r donors /\ select r) rows
Proof
  simp[policy_frontier_service,EVERY_MEM] >> metis_tac[]
QED

(* A separating observation needs only one birth. Agreement over allowed
   births quantifies over arbitrarily many later rows and repeated rows. *)
Theorem future_agreement_iff_on_births:
  let left = restored_donors bank w p; right = restored_donors bank w q in
  serviceable (\r. F) select left current /\ serviceable (\r. F) select right current ==>
    ((!extra. EVERY allowed extra ==>
       (serviceable (\r. F) select left (current ++ extra) <=>
        serviceable (\r. F) select right (current ++ extra))) <=>
     !r. allowed r ==>
       ((MEM r left /\ select r) <=> (MEM r right /\ select r)))
Proof
  simp[LET_THM,archived_offline_cases,EVERY_APPEND] >> strip_tac >>
  asm_simp_tac bool_ss [] >> eq_tac
  >- (strip_tac >> gen_tac >> strip_tac >>
      qpat_x_assum `!extra. _` (qspec_then `[r]` mp_tac) >> simp[])
  >> simp[EVERY_MEM] >> metis_tac[]
QED

(* Both resident continuations display 23 now. Their retained source
   receipts determine whether case 13, newly visible at the revisit cut,
   can be discharged without asking a remote vat. *)
Theorem same_current_value_different_offline_continuations:
  let current = [(11n,[17n;23]);(12,[23;31])] in
  let born = (13n,[19n;23]) in
  let library = (\slot bit. if bit then
      (([100n;1],current ++ [born]),FrameLeaf [100;1] [1;0;1])
    else (([100n;2],current),FrameLeaf [100;2] [1;0])) in
  let holds = restored_donors library 23 in
  let revisit = current ++ [born] in
    common_value current 23 /\ common_value revisit 23 /\
    policy_debt (\r. T) (holds (ab_frame F)) revisit = [born] /\
    policy_debt (\r. T) (holds (ab_frame T)) revisit = [] /\
    ~serviceable (\r. F) (\r. T) (holds (ab_frame F)) revisit /\
    serviceable (\r. F) (\r. T) (holds (ab_frame T)) revisit
Proof
  EVAL_TAC
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "identityHolonomy");
