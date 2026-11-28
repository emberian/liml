Theory circleTransportReadback
Ancestors circleTransportExecution circleTransportWire circleTransportWireLaws
          circleTransportCodec circleTransportCut circleTransportClaim
          circleTransportObservation circleTransport vatTranslation vatWire
          calculusWire residentCalculus requestMoveExecution ml_translator integer list
Libs Cooper

(* Pull an arbitrary receiving coordinate back to the old observer at a cut.
   Its intermediate preimage can differ from the seed in the suspended frame. *)
Definition ctr_read_def:
  ctr_read source receiving p y =
    ct_act source p (ct_act receiving (ct_reverse p) y)
End

Theorem ctr_telescope_read:
  ctr_read source receiving p (ct_act receiving p x) = ct_act source p x
Proof simp[ctr_read_def,ct_act_inverse]
QED

Theorem ctr_universal_read:
  (!x. Q (ct_act receiving p x) = P (ct_act source p x)) <=>
  (!y. Q y = P (ctr_read source receiving p y))
Proof metis_tac[ctr_read_def,ct_act_inverse]
QED

Theorem ctr_read_compose:
  ctr_read a b p (ctr_read b c p z) = ctr_read a c p z
Proof simp[ctr_read_def,ct_act_inverse]
QED

Theorem ctr_read_clock_legs:
  ctr_read s r p (ctr_read s r q y) = ctr_read s r (p ++ q) y
Proof
  PURE_ONCE_REWRITE_TAC[GSYM ct_value_injective] >>
  Cases_on `s` >> Cases_on `r` >>
  simp[ctr_read_def,ct_act_value,ct_degree_reverse,ct_degree_append,ct_neg_value,ct_add_value] >>
  Cooper.COOPER_TAC
QED

Theorem ctr_read_denotation:
  P (ct_value (ctr_read source receiving p y)) =
  cto_reindex source receiving p P (ct_value y)
Proof
  Cases_on `source` >> Cases_on `receiving` >>
  simp[ctr_read_def,cto_reindex_def,cto_delta_def,ct_act_value,ct_degree_reverse,ct_neg_value] >>
  AP_TERM_TAC >> Cooper.COOPER_TAC
QED

Definition ctr_gate_def:
  ctr_gate (old,z,p,k,tr) i =
    ctw_encode (CTWClaim ((old,z,p,k,tr),old,0,[i]))
End

Theorem ctr_gate_exact:
  ct_wire (ctr_gate (old,z,p,k,tr) i) =
    (if ct_verify (old,z,p,k,tr) /\ i <= k then [1;0] else [0])
Proof
  simp[ctr_gate_def,ctw_run_def,ctw_claim_def,ct_claim_losses_same_law,ctw_put_nums_def]
QED

Definition ctr_returns_def:
  ctr_returns req reply <=>
    AppReturns (LIST_TYPE NUM (ctw_encode req)) ct_wire_v (LIST_TYPE NUM reply)
End

Theorem ctr_request_returns:
  ctr_returns req (ctw_run req)
Proof
  REWRITE_TAC[ctr_returns_def] >>
  mp_tac (Q.INST [`input` |-> `ctw_encode req`] ct_wire_returns) >>
  REWRITE_TAC[ctw_wire_encoded]
QED

Theorem ctr_four_native_stages:
  ct_verify (s,z,p,k,tr) /\ i <= k ==>
    let pre = TAKE i p;
        undo = ct_reverse pre;
        at_base = ct_act r undo y
    in
     AppReturns (LIST_TYPE NUM (ctr_gate (s,z,p,k,tr) i)) ct_wire_v (LIST_TYPE NUM [1;0]) /\
     ctr_returns (CTWInverse pre) (1::ct_put_path undo) /\
     ctr_returns (CTWApply (r,y,undo)) (1::ct_put_int at_base) /\
     ctr_returns (CTWApply (s,at_base,pre)) (1::ct_put_int (ctr_read s r pre y))
Proof
  strip_tac >> simp[LET_THM,ctr_read_def] >>
  conj_tac >- metis_tac[ctr_gate_exact,ct_wire_returns] >>
  metis_tac[ctr_request_returns,ctw_run_def]
QED

Definition ctr_observer_packet_def:
  ctr_observer_packet fs body y =
    20 :: rc_inst_packet fs [] [RNat;RNat] (MAP RLit (ct_put_int y)) body RNat RNat
End

(* Reply words include ordinary refusal at the current evidence cut.
   Quantification over all resumption tickets makes the reindexed observer unique. *)
Theorem ctr_resident_observer:
  (!x. Q (ct_act r p x) = vat_wire (ctr_observer_packet fs body (ct_act s p x))) <=>
  (!y. Q y = vat_wire (ctr_observer_packet fs body (ctr_read s r p y)))
Proof
  mp_tac (Q.INST [`P` |-> `\y. vat_wire (ctr_observer_packet fs body y)`,
                  `source` |-> `s`, `receiving` |-> `r`]
                 (INST_TYPE [alpha |-> ``:num list``] ctr_universal_read)) >>
  simp[]
QED

Theorem ctr_native_callback_returns:
  AppReturns (LIST_TYPE NUM (ctr_observer_packet fs body (ctr_read s r p (ct_act r p x))))
             vat_wire_v (LIST_TYPE NUM out) <=>
  vat_wire (ctr_observer_packet fs body (ct_act s p x)) = out
Proof simp[ctr_telescope_read,worker_returns_exact]
QED
