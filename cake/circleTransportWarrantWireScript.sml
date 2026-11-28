Theory circleTransportWarrantWire
Ancestors circleTransportWarrant circleTransportClaim circleTransportExecution
          circleTransportWire circleTransportWireLaws circleTransportCut circleTransport
          requestMoveExecution vatTranslation vatWire calculusWire residentChecker
          residentCalculus ml_translator list

(* A packet sent to the ordinary receiving vat.  The value and the ground
   type use the relocated root and the original observation's local ordinal. *)
Definition ctw_known_packet_def:
  ctw_known_packet fs r q m x =
    17::rc_check_packet fs [] (RKnown r q (ctw_observation_key m x))
                             (RGround (RLit r) (RLit q))
End

Theorem ctw_known_returns:
  AppReturns (LIST_TYPE NUM (ctw_known_packet fs r q m x)) vat_wire_v
             (LIST_TYPE NUM [1]) <=>
  MEM (r,q,ctw_observation_key m x) fs
Proof
  simp[ctw_known_packet_def,worker_returns_exact,wire_contextual_check,rc_answer_def,
       GSYM ctw_ground_claim_def,ctw_ground_claim_iff] >> rw[]
QED

(* One frozen observation at a verified frontier. The two closures agree:
   an empty native loss report lets the old fact discharge the actual receiving
   check iff the two observation payloads coincide. The receiver independently
   grants a new value by placing the new triple in its own current facts. *)
Theorem ctw_native_singleton_warrant:
  ct_verify (old,z,p,k,tr) /\ i <= k ==>
  AppReturns (LIST_TYPE NUM (ctw_encode (CTWClaim ((old,z,p,k,tr),new,m,[i]))))
             ct_wire_v
    (LIST_TYPE NUM (if ct_observes m (ct_act old (TAKE i p) z) (ct_act new (TAKE i p) z)
                    then [1;0] else [1;1;i])) /\
  (AppReturns
    (LIST_TYPE NUM (ctw_known_packet [(r,q,ctw_observation_key m (ct_act old (TAKE i p) z))]
                       r q m (ct_act new (TAKE i p) z)))
    vat_wire_v (LIST_TYPE NUM [1]) <=>
    ct_observes m (ct_act old (TAKE i p) z) (ct_act new (TAKE i p) z))
Proof
  strip_tac >> conj_tac
  >- (mp_tac (Q.INST [`input` |-> `ctw_encode (CTWClaim ((old,z,p,k,tr),new,m,[i]))`]
                         ct_wire_returns) >>
      simp[ctw_run_def,ctw_claim_def,ct_claim_losses_def,ctw_put_nums_def] >> rw[] >> fs[])
  >> simp[ctw_known_returns,ctw_observation_key_iff] >> metis_tac[]
QED

Theorem ctw_native_hole_iff:
  MEM (r,q,v) (ctw_ground_holes fs r law z p claims) <=>
  ?k m. MEM (k,m) claims /\ q = THE (INDEX_OF (k,m) claims) /\
        v = ctw_observation_key m (ct_act law (TAKE k p) z) /\
        ~AppReturns (LIST_TYPE NUM (ctw_known_packet fs r q m (ct_act law (TAKE k p) z)))
                    vat_wire_v (LIST_TYPE NUM [1])
Proof
  simp[ctw_hole_member_iff,ctw_known_returns,ctw_ground_row_def,pairTheory.EXISTS_PROD] >>
  metis_tac[]
QED
