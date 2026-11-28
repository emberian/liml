Theory circleTransportMemoryWarrant
Ancestors circleTransportClockMemory circleTransportQueryRegrade circleTransportOpenQuery
          circleTransportWarrantWire circleTransportWarrant circleTransport
          calculusWire residentCalculus requestMoveExecution vatTranslation vatWire
          ml_translator integer gcd divides list

(* The reconstructed component is submitted to the existing contextual
   judgment, with this vat's current facts and the original named slot. *)
Definition ctmw_packet_def:
  ctmw_packet fs r q old fresh key =
    17::rc_check_packet fs [] (RKnown r q (ctm_recover old fresh key))
                             (RGround (RLit r) (RLit q))
End

Theorem ctmw_same_packet:
  divides n (lcm m 2) ==>
  ctmw_packet fs r q m n (ctm_key m (ctg_gap F T past)) =
  ctw_known_packet fs r q n (ctq_ticket (ctg_gap F T past))
Proof
  strip_tac >>
  `ctm_recover m n (ctm_key m (ctg_gap F T past)) = ctm_key n (ctg_gap F T past)`
    by metis_tac[ctm_recover_complete] >>
  simp[ctmw_packet_def,ctw_known_packet_def,ctm_key_def]
QED

Theorem ctmw_decides_current_cut:
  divides n (lcm m 2) ==>
  (AppReturns (LIST_TYPE NUM (ctmw_packet fs r q m n (ctm_key m (ctg_gap F T past))))
       vat_wire_v (LIST_TYPE NUM [1]) <=>
   MEM (r,q,ctm_key n (ctg_gap F T past)) fs)
Proof simp[ctmw_same_packet,ctw_known_returns,ctm_key_def]
QED

(* Even arbitrary reconstruction code cannot choose between these two
   outcomes if its only private-history input is the archived key.
   The witness cuts and jobs use the same slot and the same current facts. *)
Theorem ctmw_refused_reconstruction:
  ~divides n (lcm m 2) ==>
  let a = [] : (ct_int list # unit) list; b = [([CPos (lcm m 2 DIV 2)],())];
      x = ctg_gap F T a; y = ctg_gap F T b; fs = [(r,q,ctm_key n x)]
  in ctm_key m x = ctm_key m y /\
     AppReturns (LIST_TYPE NUM (ctw_known_packet fs r q n (ctq_ticket x)))
       vat_wire_v (LIST_TYPE NUM [1]) /\
     ~AppReturns (LIST_TYPE NUM (ctw_known_packet fs r q n (ctq_ticket y)))
       vat_wire_v (LIST_TYPE NUM [1])
Proof
  strip_tac >> drule ctm_separating_histories >>
  simp[ctw_known_returns,GSYM ctm_key_def,LET_THM] >> metis_tac[]
QED
