Theory capsuleResumeExecution
Ancestors
  capsuleExecution capsuleObservation openImageExecution openImageReplay
  frontierReplay openImage list pair option arithmetic

(* Only a computing receipt can be resumed. A refused read may also carry
   a nonempty kept prefix, but it does not assert that its requested tape
   was accepted. *)
Triviality cr_live:
  oi_run old new e saved fs grants n = (out,kept) /\ out <> OIBad /\
  (!i. out <> OIEdit i /\ out <> OIStale i) ==>
  oi_image_ok old e /\ oi_image_ok new e /\ ALL_DISTINCT (MAP FST fs) /\
  ?p q. oe_prefix old new fs e e saved p q /\
        oi_drive new fs grants n q saved = (out,kept)
Proof
  strip_tac >>
  Cases_on `oi_image_ok old e /\ oi_image_ok new e /\ ALL_DISTINCT (MAP FST fs)`
  >- (Cases_on `oi_load old new fs e e 0 saved` >>
      rename1 `oi_load _ _ _ _ _ _ _ = (stage,prefix)` >>
      Cases_on `stage` >> gvs[oi_run_def] >>
      fs[oe_loaded_tape] >> gvs[] >> metis_tac[]) >>
  fs[oi_run_def] >> gvs[]
QED

Triviality cr_loaded:
  oi_image_ok old e /\ oi_image_ok new e /\ ALL_DISTINCT (MAP FST fs) /\
  oe_prefix old new fs e e saved p q ==>
  oi_run old new e saved fs grants n = oi_drive new fs grants n q saved
Proof
  strip_tac >>
  `oi_load old new fs e e 0 saved = (OILoaded p q,saved)`
    by simp[oe_loaded_tape] >>
  simp[oi_run_def]
QED

Triviality cr_segment:
  oe_prefix old new fs e e saved p q /\
  oi_drive new fs grants n q saved = (out,tape) ==>
  ?u. oe_prefix new new fs e e tape u u /\ oix_observe new fs grants u tape = out
Proof
  simp[oe_prefix_def,Once oix_exact_reach] >> strip_tac >>
  rename1 `oi_pc new q ext = SOME u` >>
  qexists_tac `u` >> gvs[GSYM oix_control,af_control_append,af_valid_def]
QED

Triviality cr_yield_pc:
  oix_observe code fs grants u tape = OIYield pc ==> u = pc
Proof
  Cases_on `oi_fetch code u` >> simp[oix_observe_def,oi_step_def] >>
  Cases_on `x` >> simp[oix_observe_def,oi_step_def] >>
  BasicProvers.every_case_tac >> simp[]
QED

Triviality cr_written:
  oix_observe code fs grants u tape = OIWrote pc g v ==>
  u = pc /\ oi_drive code gs now 0 u tape =
   ((if MEM g now then OIWrote pc g v else OIDenied pc g),tape)
Proof
  Cases_on `oi_fetch code u` >> simp[oix_observe_def,oi_step_def,oi_drive_def] >>
  Cases_on `x` >> simp[oix_observe_def,oi_step_def,oi_drive_def] >>
  BasicProvers.every_case_tac >> simp[]
QED

Triviality cr_sem_split:
  oi_run old new e saved fs grants n = (OIYield pc,tape) ==>
  oi_run old new e saved fs grants (n+m) =
    oi_run new new e tape fs grants m
Proof
  strip_tac >>
  drule cr_live >> simp[] >> strip_tac >>
  drule_all cr_segment >> strip_tac >>
  `u = pc` by metis_tac[cr_yield_pc] >>
  gvs[] >>
  `oi_run old new e saved fs grants (n+m) = oi_drive new fs grants (n+m) q saved`
    by (irule cr_loaded >> simp[] >> qexists_tac `p` >> simp[]) >>
  `oi_run new new e tape fs grants m = oi_drive new fs grants m pc tape`
    by (irule cr_loaded >> simp[] >> qexists_tac `pc` >> simp[]) >>
  once_rewrite_tac[ADD_COMM] >> asm_rewrite_tac[] >> irule oix_more_fuel >> simp[]
QED

Triviality cr_sem_regrant:
  oi_run old new e saved fs grants n = (OIWrote pc g v,tape) /\
  ALL_DISTINCT (MAP FST gs) ==>
  (oi_run new new e tape gs now 0 =
     ((if MEM g now then OIWrote pc g v else OIDenied pc g),tape) <=>
   af_valid (ALOOKUP gs) tape)
Proof
  strip_tac >>
  drule cr_live >> simp[] >> strip_tac >>
  drule_all cr_segment >> strip_tac >>
  drule cr_written >> strip_tac >> gvs[] >>
  eq_tac
  >- (Cases_on `MEM g now` >> simp[] >> strip_tac >>
      drule cr_live >> simp[] >> strip_tac >> fs[oe_prefix_def]) >>
  strip_tac >>
  `oe_prefix new new gs e e tape pc pc` by fs[oe_prefix_def] >>
  metis_tac[cr_loaded]
QED

Triviality cr_live_result:
  out <> OIBad ==> (oi_result res = oi_result (out,tape) <=> res = (out,tape))
Proof
  Cases_on `res` >> simp[oi_result_injective] >> metis_tac[]
QED

Theorem translated_capsule_observe:
  AppReturns (LIST_TYPE NUM (27::oi_packet old new e saved fs grants n))
    vat_wire_v (LIST_TYPE NUM words) ==>
  oi_observe words = SOME (oi_run old new e saved fs grants n)
Proof
  rw[translated_capsule_exact] >>
  metis_tac[oi_wire_packet,oi_observe_packet]
QED

(* The premise is the actual encoded yield delivered by the first worker.
   Restarting at the image entry with that tape and only the remaining
   budget gives exactly the same result words as a single longer call.
   The original and edited control tables can be different. *)
Theorem translated_capsule_budget_split:
  AppReturns (LIST_TYPE NUM (27::oi_packet old new e saved fs grants n))
    vat_wire_v (LIST_TYPE NUM (oi_result (OIYield pc,tape))) ==>
  (AppReturns (LIST_TYPE NUM (27::oi_packet new new e tape fs grants m))
    vat_wire_v (LIST_TYPE NUM words) <=>
   AppReturns (LIST_TYPE NUM (27::oi_packet old new e saved fs grants (n+m)))
    vat_wire_v (LIST_TYPE NUM words))
Proof
  rewrite_tac[translated_capsule_exact] >> strip_tac >>
  `oi_run old new e saved fs grants n = (OIYield pc,tape)`
    by fs[cr_live_result] >>
  `oi_run old new e saved fs grants (n+m) = oi_run new new e tape fs grants m`
    by (irule cr_sem_split >> simp[]) >>
  asm_rewrite_tac[]
QED

(* A released write contains a historical observation. Reopening that
   very tape under a new cut must revalidate every answer and clock bit.
   At the recovered PC the recipient's grant alone governs enactment. *)
Theorem translated_capsule_recheck_write:
  AppReturns (LIST_TYPE NUM (27::oi_packet old new e saved fs grants n))
    vat_wire_v (LIST_TYPE NUM (oi_result (OIWrote pc g v,tape))) /\
  ALL_DISTINCT (MAP FST gs) ==>
  (AppReturns (LIST_TYPE NUM (27::oi_packet new new e tape gs now 0))
    vat_wire_v (LIST_TYPE NUM (oi_result
      ((if MEM g now then OIWrote pc g v else OIDenied pc g),tape))) <=>
   af_valid (ALOOKUP gs) tape)
Proof
  `(if MEM g now then OIWrote pc g v else OIDenied pc g) <> OIBad`
    by (Cases_on `MEM g now` >> simp[]) >>
  rewrite_tac[translated_capsule_exact] >> strip_tac >>
  `oi_run old new e saved fs grants n = (OIWrote pc g v,tape)`
    by fs[cr_live_result] >>
  simp[cr_live_result] >>
  irule cr_sem_regrant >> metis_tac[]
QED
