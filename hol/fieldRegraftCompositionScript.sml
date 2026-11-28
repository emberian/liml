Theory fieldRegraftComposition
Ancestors
  fieldRegraftWalk dependentCoordinateProgram replyProtocol openImage list option pair arithmetic

(* The middle receipt, address and environment are present in the two staged
   interviews. A direct program sees only the endpoints. State explicitly
   when its numerical readout recovers the staged result. *)
Definition frc_triangle_def:
  frc_triangle p q r ab bc cd <=>
    !x i a b c av bv cv y z.
      dcp_eval p [[x;i];ab;bc;a;b;av;bv] = SOME y /\
      dcp_eval q [[y;i];bc;cd;b;c;bv;cv] = SOME z ==>
      dcp_eval r [[x;i];ab;cd;a;c;av;cv] = SOME z
End

(* A syntactic row restriction sufficient for constructing the direct
   program. Row count remains observable; each regraft has seven rows. *)
Definition frc_uses_def:
  (frc_uses allow DCPFail <=> T) /\
  (frc_uses allow (DCPConst n) <=> T) /\
  (frc_uses allow (DCPField i j) <=> allow i) /\
  (frc_uses allow (DCPLookup table p) <=> frc_uses allow p) /\
  (frc_uses allow (DCPIf p q t f) <=>
   frc_uses allow p /\ frc_uses allow q /\ frc_uses allow t /\ frc_uses allow f) /\
  (frc_uses allow (DCPThen p q) <=> frc_uses allow p /\ frc_uses allow q) /\
  (frc_uses allow (DCPOrElse p q) <=> frc_uses allow p /\ frc_uses allow q) /\
  (frc_uses allow DCPRows <=> T) /\
  (frc_uses allow (DCPWidth i) <=> allow i)
End

Definition frc_row_agreement_def:
  frc_row_agreement allow hs ks <=> LENGTH hs = LENGTH ks /\
    !i. allow (SUC i) ==> oi_fetch hs i = oi_fetch ks i
End

Triviality frc_fetch:
  allow n /\ frc_row_agreement allow hs ks ==>
  oi_fetch (row::hs) n = oi_fetch (row::ks) n
Proof Cases_on `n` >> simp[frc_row_agreement_def,oi_fetch_def]
QED

Theorem frc_restricted_evaluation:
  !p. frc_uses allow p ==> !hs ks x fields. frc_row_agreement allow hs ks ==>
      dcp_eval p ((x::fields)::hs) = dcp_eval p ((x::fields)::ks)
Proof
  Induct >> simp[frc_uses_def,dcp_eval_def,dcp_focus_def] >> rpt strip_tac >>
  gvs[] >> rpt (qpat_x_assum `!hs ks x fields. _` (qspecl_then [`hs`,`ks`] assume_tac)) >>
  simp[] >> metis_tac[frc_fetch,frc_row_agreement_def]
QED

Definition frc_source_def:
  frc_source i <=> i = 0n \/ i = 1 \/ i = 3 \/ i = 5
End

Definition frc_destination_def:
  frc_destination i <=> i = 0n \/ i = 2 \/ i = 4 \/ i = 6
End

Triviality frc_source_frame:
  frc_row_agreement frc_source [ab;bc;a;b;av;bv] [ab;cd;a;c;av;cv]
Proof rw[frc_row_agreement_def,frc_source_def,DECIDE ``SUC i = 3 <=> i = 2``,
     DECIDE ``SUC i = 5 <=> i = 4``] >> EVAL_TAC
QED

Triviality frc_destination_frame:
  frc_row_agreement frc_destination [bc;cd;b;c;bv;cv] [ab;cd;a;c;av;cv]
Proof rw[frc_row_agreement_def,frc_destination_def,DECIDE ``SUC i = 2 <=> i = 1``,
     DECIDE ``SUC i = 4 <=> i = 3``,DECIDE ``SUC i = 6 <=> i = 5``] >> EVAL_TAC
QED

(* To preserve refusal as well, the direct readout must recover the second
   partial result (including NONE) wherever the first stage returned y. *)
Definition frc_factor_def:
  frc_factor p q r ab bc cd <=>
    !x i a b c av bv cv y.
      dcp_eval p [[x;i];ab;bc;a;b;av;bv] = SOME y ==>
      dcp_eval r [[x;i];ab;cd;a;c;av;cv] = dcp_eval q [[y;i];bc;cd;b;c;bv;cv]
End

Theorem frc_factor_triangle:
  frc_factor p q r ab bc cd ==> frc_triangle p q r ab bc cd
Proof simp[frc_factor_def,frc_triangle_def] >> metis_tac[]
QED

Theorem frc_then_factor:
  frc_uses frc_source p /\ frc_uses frc_destination q ==>
  frc_factor p q (DCPThen p q) ab bc cd
Proof
  simp[frc_factor_def] >> rpt strip_tac >> simp[dcp_compose] >>
  `dcp_eval p [[x;i];ab;cd;a;c;av;cv] = SOME y`
    by metis_tac[frc_restricted_evaluation,frc_source_frame] >>
  simp[] >> metis_tac[frc_restricted_evaluation,frc_destination_frame]
QED

Theorem frc_then_triangle:
  frc_uses frc_source p /\ frc_uses frc_destination q ==>
  frc_triangle p q (DCPThen p q) ab bc cd
Proof metis_tac[frc_factor_triangle,frc_then_factor]
QED

(* The shared intermediate derivative is deterministic, so the middle run
   produced by P is exactly the middle run consumed by Q. The final support
   comes from the same addressed field at the same destination state. *)
Theorem frc_one_triangle:
  frc_triangle p q r ab bc cd /\
  frw_one p i ab bc a b x = FRWField y a' b' ds /\
  frw_one q i bc cd b c y = FRWField z b'' c' es ==>
  b' = b'' /\ frw_one r i ab cd a c x = FRWField z a' c' es
Proof simp[frw_one_field] >> rpt strip_tac >> gvs[] >> metis_tac[frc_triangle_def]
QED

Theorem frc_walk_triangle:
  frc_triangle p q r ab bc cd ==>
  !xs i a b c ys ds zs es.
    frw_walk p i ab bc a b xs = FRWMoved ys ds /\
    frw_walk q i bc cd b c ys = FRWMoved zs es ==>
    frw_walk r i ab cd a c xs = FRWMoved zs es
Proof
  strip_tac >> Induct >- simp[frw_walk_def] >> rpt gen_tac >>
  simp[frw_cons_moved] >> strip_tac >> gvs[frw_cons_moved] >>
  imp_res_tac frc_one_triangle >> gvs[] >> metis_tac[]
QED

Theorem frc_then_walk:
  frc_uses frc_source p /\ frc_uses frc_destination q /\
  frw_walk p i ab bc a b xs = FRWMoved ys ds /\
  frw_walk q i bc cd b c ys = FRWMoved zs es ==>
  frw_walk (DCPThen p q) i ab cd a c xs = FRWMoved zs es
Proof metis_tac[frc_walk_triangle,frc_then_triangle]
QED

Theorem frc_one_refusal:
  frc_factor p q r ab bc cd /\ frw_one p i ab bc a b x = FRWField y a' b' ds /\
  frw_one q i bc cd b c y = FRWBreak why ==>
  frw_one r i ab cd a c x = FRWBreak why
Proof
  simp[frw_one_field,frw_one_stop] >> rpt strip_tac >> gvs[] >> metis_tac[frc_factor_def]
QED

Theorem frc_walk_factor:
  frc_factor p q r ab bc cd ==>
  !xs i a b c ys ds.
  frw_walk p i ab bc a b xs = FRWMoved ys ds ==>
  frw_walk r i ab cd a c xs = frw_walk q i bc cd b c ys
Proof
  strip_tac >> Induct >- simp[frw_walk_def] >> rpt gen_tac >>
  simp[frw_cons_moved] >> strip_tac >> gvs[] >> simp[frw_walk_def] >>
  Cases_on `frw_one q i bc cd b c y`
  >- (imp_res_tac frc_one_refusal >> simp[]) >>
  imp_res_tac frc_factor_triangle >> imp_res_tac frc_one_triangle >> gvs[] >> metis_tac[]
QED

Theorem frc_then_walk_exact:
  frc_uses frc_source p /\ frc_uses frc_destination q /\
  frw_walk p i ab bc a b xs = FRWMoved ys ds ==>
  frw_walk (DCPThen p q) i ab cd a c xs = frw_walk q i bc cd b c ys
Proof metis_tac[frc_then_factor,frc_walk_factor]
QED

(* The first program can inspect the intermediate field's ground address.
   Keep both endpoints and all three receipts fixed and vary just that
   address. Even a one-field direct program cannot reproduce both routes. *)
Definition frc_ground_field_def:
  frc_ground_field root = (RPRead (RGround (RLit root) (RLit 9)) (RPReturn RNat (RLit 0)),[])
End

Theorem frc_read_middle:
  frw_walk (DCPField 4 1) i ab bc (frc_ground_field old) (frc_ground_field mid) [x] =
    FRWMoved [mid] [(mid,9,mid)] /\
  frw_walk (DCPField 0 0) i bc cd (frc_ground_field mid) (frc_ground_field dest) [mid] =
    FRWMoved [mid] [(dest,9,mid)]
Proof
  simp[frw_walk_def,frw_one_def,frw_head_def,frw_prefix_def,frc_ground_field_def,rp_peek_def,
       frw_address_def,dcp_eval_def,oi_fetch_def] >> EVAL_TAC
QED

Theorem frc_hidden_middle_obstruction:
  ~?r. !mid ys ds zs es.
    frw_walk (DCPField 4 1) i ab bc (frc_ground_field old) (frc_ground_field mid) [x] = FRWMoved ys ds /\
    frw_walk (DCPField 0 0) i bc cd (frc_ground_field mid) (frc_ground_field dest) ys = FRWMoved zs es ==>
    frw_walk r i ab cd (frc_ground_field old) (frc_ground_field dest) [x] = FRWMoved zs es
Proof
  strip_tac >>
  `!mid. frw_walk r i ab cd (frc_ground_field old) (frc_ground_field dest) [x] =
          FRWMoved [mid] [(dest,9,mid)]` by metis_tac[frc_read_middle] >>
  pop_assum (fn th => mp_tac (Q.SPEC `0n` th) >> mp_tac (Q.SPEC `1n` th)) >> simp[]
QED
