Theory replyExperimentMachineCut
Ancestors replyExperimentSearch replyExperimentMachineSearch replyExperimentMachine framedFutureExample
          replyAdaptive replyProtocol replyProtocolService list

(* The first field demands a ground witness. A second numerical input
   affects the return only on clock 5. Compare real issued field archives
   under the same observer before and after an asymmetric donation. *)
Definition rem_clock_schema_def:
  rem_clock_schema = RPRead (RGround (RLit 4) (RLit 8)) (RPRead RNat
     (RPIf (RVar 5) (RLit 5) (RPReturn RNat (RVar 0)) (RPReturn RNat (RLit 0))))
End

Definition rem_clocks_def:
  rem_clocks menu base target =
    rem_compare menu (rp_archive 203 [] rem_clock_schema (ffx_flight 2 [T;F])) base
                     (rp_archive 203 [] rem_clock_schema (ffx_flight 3 [F;T])) target
End

(* At the common initial cut, the optimal experiment must first enable a
   common send. Its second send brings out the difference in results. After
   an asymmetric donation, a single attempted send reveals unequal admission. *)
Theorem rem_clock_frontier:
  let v = SUC n; fs = ffx_cut; gs = (4,8,v)::fs in
    rem_clocks [0] fs fs = REMSame /\
    rem_clocks [v] fs fs = REMApart [RPADonate [(4,8,v)];RPASend v;RPASend v] /\
    rem_clocks [v] gs fs = REMApart [RPASend v] /\
    rem_clocks [v] gs gs = REMApart [RPASend v;RPASend v] /\
    rem_clocks [v] gs ffx_revoked = REMUnavailable F T
Proof EVAL_TAC >> simp[res_pay_def]
QED
