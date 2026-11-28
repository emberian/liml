Theory fieldCheckpointReach
Ancestors fieldRegraftOrigin fieldRegraftService fieldRegraftWords replyProtocolService list

(* One edge records the actual bytes on both sides of a successful regraft
   whose destination still awaits a field. The target cut stays attached
   to its own run, even if two resulting checkpoint packets are identical. *)
Definition fcp_edge_def:
  fcp_edge raw oldOut moved newOut archive live <=>
    ?hist program a past p flight b q target body.
      frg_parse raw = SOME (hist,live,program,a,past,p,flight,b,q,target) /\
      frg_wire raw = frg_success moved newOut /\ newOut = 8::body /\
      oldOut = rp_wire (rp_packet hist [] (rp_archive a past p flight)) /\
      archive = rp_archive b moved q target
End

Theorem fcp_success_inj[simp]:
  frg_success xs a = frg_success ys b <=> xs = ys /\ a = b
Proof
  simp[frg_success_def] >> metis_tac[APPEND_11_LENGTH]
QED

Theorem fcp_edge_functional:
  fcp_edge raw x xs y a f /\ fcp_edge raw x' xs' y' a' f' ==>
  x = x' /\ xs = xs' /\ y = y' /\ a = a' /\ f = f'
Proof simp[fcp_edge_def] >> rpt strip_tac >> gvs[]
QED

(* Exactly the open results are represented. Parsing the original frame
   uniquely supplies its historical checkpoint, live evidence and archive. *)
Theorem fcp_covers_open:
  (?old archive live. fcp_edge raw old moved (8::body) archive live) <=>
  frg_wire raw = frg_success moved (8::body)
Proof
  eq_tac >- (simp[fcp_edge_def] >> metis_tac[]) >>
  Cases_on `frg_parse raw` >- simp[frg_wire_def,frg_wire_with_def,frg_success_def] >>
  PairCases_on `x` >> simp[fcp_edge_def]
QED

Theorem fcp_reopen:
  fcp_edge raw old moved out archive live ==>
    (?body. old = 8::body) /\ out = rp_wire (rp_packet live [] archive)
Proof
  simp[fcp_edge_def] >> rpt strip_tac >>
  gvs[frg_wire_def,frg_wire_with_def] >>
  qpat_x_assum `frg_serve _ _ _ _ _ _ _ _ _ _ = _`
    (mp_tac o REWRITE_RULE[frg_success_def]) >>
  disch_then (strip_assume_tac o MATCH_MP frg_native_origin) >>
  gvs[] >>
  `moved ++ (8::body) = ys ++ rp_wire (rp_packet live [] (rp_archive b ys q target))`
    by simp[] >> metis_tac[APPEND_11_LENGTH]
QED

Definition fcp_view_def:
  fcp_view see raw v <=>
    ?old moved out archive live.
      fcp_edge raw old moved out archive live /\ v = see old moved out
End

Definition fcp_slice_def:
  fcp_slice roster see raw v <=> roster raw /\ fcp_view see raw v
End

Theorem fcp_view_exact:
  fcp_edge raw old moved out archive live ==>
    (fcp_view see raw v <=> v = see old moved out)
Proof simp[fcp_view_def] >> metis_tac[fcp_edge_functional]
QED

(* Acceptance is the outcome of the entire next field step. In particular,
   a returned missing-facts report cannot justify this proposition. *)
Definition fcp_advance_def:
  fcp_advance live archive w <=>
    ?tail. rp_wire (rp_packet live [w] archive) = 8::tail \/
           rp_wire (rp_packet live [w] archive) = 9::tail
End

Definition fcp_can_def:
  fcp_can raw w <=>
    ?old moved out archive live.
      fcp_edge raw old moved out archive live /\ fcp_advance live archive w
End

Theorem fcp_can_exact:
  fcp_edge raw old moved out archive live ==>
    (fcp_can raw w <=> fcp_advance live archive w)
Proof simp[fcp_can_def] >> metis_tac[fcp_edge_functional]
QED
