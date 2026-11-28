Theory methodWorkerExecution
Ancestors
  capsuleExecution capsuleObservation openMethodReplay openMethodExecution openMethod
  openImage list pair option arithmetic

(* These are ordinary opcode-27 packets. On the wire the executable image
   stores only flat counters. The source interpreter works with caller
   sites and private method slots throughout its replay and execution. *)
Definition mw_request_def:
  mw_request ow w old ms new ns entry saved fs grants fuel =
    27::oi_packet (om_compile ow old ms) (om_compile w new ns)
                  (om_frame ow (entry,0)) saved fs grants fuel
End

Theorem translated_method_run:
  om_wf ow old ms entry /\ om_wf w new ns entry /\
  om_frame ow (entry,0) = om_frame w (entry,0) /\ ALL_DISTINCT (MAP FST fs) ==>
  (AppReturns (LIST_TYPE NUM (mw_request ow w old ms new ns entry saved fs grants fuel))
      vat_wire_v (LIST_TYPE NUM words) <=>
   words = let (out,tape) = mw_run old ms new ns entry saved fs grants fuel in
             oi_result (mw_verdict_at w out,tape))
Proof
  strip_tac >>
  mp_tac (Q.INST [`w` |-> `ow`,`v` |-> `w`] mw_run_compiles) >>
  Cases_on `mw_run old ms new ns entry saved fs grants fuel` >>
  simp[mw_request_def,translated_capsule_exact] >> metis_tac[]
QED

Definition mw_readdress_def:
  mw_readdress w v p = om_frame v (p DIV w,p MOD w)
End

Definition mw_relayout_def:
  mw_relayout w v OIBad = OIBad /\
  mw_relayout w v (OIEdit j) = OIEdit j /\ mw_relayout w v (OIStale j) = OIStale j /\
  mw_relayout w v (OIParked p q) = OIParked (mw_readdress w v p) q /\
  mw_relayout w v (OIYield p) = OIYield (mw_readdress w v p) /\
  mw_relayout w v (OIValue p a) = OIValue (mw_readdress w v p) a /\
  mw_relayout w v (OIWrote p g a) = OIWrote (mw_readdress w v p) g a /\
  mw_relayout w v (OIDenied p g) = OIDenied (mw_readdress w v p) g
End

Theorem mw_readdress_source:
  om_bound w host s ==> mw_readdress w v (om_frame w s) = om_frame v s
Proof
  PairCases_on `s` >> simp[om_bound_def,om_frame_def,mw_readdress_def] >> strip_tac >>
  `(s0 * w + s1) DIV w = s0` by (irule DIV_UNIQUE >> qexists_tac `s1` >> simp[]) >>
  `(s0 * w + s1) MOD w = s1` by (irule MOD_UNIQUE >> qexists_tac `s0` >> simp[]) >>
  fs[ADD_COMM,MULT_COMM]
QED

Theorem mw_relayout_source:
  om_bound w host (mw_live_frame result) ==>
  mw_relayout w v (ome_encode w result) = ome_encode v result
Proof
  Cases_on `result` >> simp[mw_live_frame_def,mw_relayout_def,ome_encode_def] >>
  metis_tac[mw_readdress_source]
QED

Triviality mw_verdict_good[simp]:
  mw_verdict_at w out <> OIBad
Proof
  Cases_on `out` >> simp[mw_verdict_at_def] >>
  rename1 `ome_encode _ z <> OIBad` >> Cases_on `z` >> simp[ome_encode_def]
QED

Triviality mw_completed_relayout:
  om_wf w new ns entry /\ mw_run old ms new ns entry saved fs grants fuel = (out,tape) ==>
  mw_relayout w v (mw_verdict_at w out) = mw_verdict_at v out
Proof
  Cases_on `out` >> simp[mw_relayout_def,mw_verdict_at_def] >>
  metis_tac[mw_run_bound,mw_relayout_source]
QED

(* Every actual result word of the first worker is decoded. Recompiling
   both tables at a different admissible width preserves the entire tape,
   including proof bits. Only control locations are repacked; replay failure
   offsets, returned values, grant identities and denied writes persist. *)
Theorem translated_method_relayout:
  om_wf ow old ms entry /\ om_wf w new ns entry /\ om_frame ow (entry,0) = om_frame w (entry,0) /\
  om_wf ov old ms entry /\ om_wf v new ns entry /\ om_frame ov (entry,0) = om_frame v (entry,0) /\
  ALL_DISTINCT (MAP FST fs) /\
  AppReturns (LIST_TYPE NUM (mw_request ow w old ms new ns entry saved fs grants fuel))
    vat_wire_v (LIST_TYPE NUM words) ==>
  ?out tape. oi_observe words = SOME (out,tape) /\
    AppReturns (LIST_TYPE NUM (mw_request ov v old ms new ns entry saved fs grants fuel))
      vat_wire_v (LIST_TYPE NUM (oi_result (mw_relayout w v out,tape)))
Proof
  strip_tac >> Cases_on `mw_run old ms new ns entry saved fs grants fuel` >>
  rename1 `mw_run _ _ _ _ _ _ _ _ _ = (out,tape)` >>
  `words = oi_result (mw_verdict_at w out,tape)`
     by (qpat_x_assum `AppReturns _ _ _` mp_tac >> simp[translated_method_run]) >>
  qexists_tac `mw_verdict_at w out` >> qexists_tac `tape` >>
  simp[oi_observe_result,translated_method_run] >>
  metis_tac[mw_completed_relayout]
QED
