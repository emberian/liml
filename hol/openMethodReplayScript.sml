Theory openMethodReplay
Ancestors
  openMethodExecution openMethod openImageExecution openImageReplay frontierReplay
  openImage alist list option pair arithmetic

(* Replay in caller/method coordinates. A new caller or method may reconstruct
   a different frame from the same answer. Compare the full current evidence,
   including its clock bit, before offering that new frame to the continuation. *)
Datatype:
  mw_stage = MWReady (num # num) (num # num) | MWEdited num | MWRevoked num
End

Definition mw_load_def:
  mw_load old ms new ns fs x y n [] = (MWReady x y,[]) /\
  mw_load old ms new ns fs x y n ((q,a,b)::rest) =
    case (om_advance old ms x q a, om_advance new ns y q a) of
      (SOME u,SOME v) =>
        if ALOOKUP fs q = SOME (a,b) then
          let (stage,kept) = mw_load old ms new ns fs u v (SUC n) rest in
            (stage,(q,a,b)::kept)
        else (MWRevoked n,[])
    | _ => (MWEdited n,[])
End

Definition mw_stage_at_def:
  mw_stage_at w v (MWReady x y) = OILoaded (om_frame w x) (om_frame v y) /\
  mw_stage_at w v (MWEdited n) = OIChanged n /\
  mw_stage_at w v (MWRevoked n) = OIRevoked n
End

Definition mw_closed_def:
  mw_closed w host ms <=>
    !s q a t. om_bound w host s /\ om_advance host ms s q a = SOME t ==> om_bound w host t
End

Theorem mw_load_compiles:
  mw_closed w old ms /\ mw_closed v new ns ==>
  !t x y n. om_bound w old x /\ om_bound v new y ==>
  oi_load (om_compile w old ms) (om_compile v new ns) fs
          (om_frame w x) (om_frame v y) n t =
    let (stage,kept) = mw_load old ms new ns fs x y n t in (mw_stage_at w v stage,kept)
Proof
  strip_tac >> Induct >- simp[mw_load_def,oi_load_def,mw_stage_at_def] >>
  gen_tac >> PairCases_on `h` >> rpt strip_tac >>
  simp[mw_load_def,oi_load_def,om_advance_correct] >>
  Cases_on `om_advance old ms x h0 h1` >> simp[mw_stage_at_def] >>
  Cases_on `om_advance new ns y h0 h1` >> simp[mw_stage_at_def] >>
  Cases_on `ALOOKUP fs h0 = SOME (h1,h2)` >> simp[mw_stage_at_def] >>
  fs[mw_closed_def] >>
  rename1 `om_advance old ms x h0 h1 = SOME xx` >>
  rename1 `om_advance new ns y h0 h1 = SOME yy` >>
  `om_bound w old xx /\ om_bound v new yy` by metis_tac[] >>
  first_x_assum (qspecl_then [`xx`,`yy`,`SUC n`] mp_tac) >>
  Cases_on `mw_load old ms new ns fs xx yy (SUC n) t` >> simp[]
QED

Theorem mw_loaded:
  !t x y n u v kept. mw_load old ms new ns fs x y n t = (MWReady u v,kept) <=>
   kept = t /\ af_valid (ALOOKUP fs) t /\
   af_control (ome_machine old ms) x t = SOME u /\
   af_control (ome_machine new ns) y t = SOME v
Proof
  Induct >- (simp[mw_load_def,af_valid_def,af_control_def] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[mw_load_def,af_control_def,ome_control_step,af_valid_def] >>
  Cases_on `om_advance old ms x h0 h1` >> simp[] >>
  Cases_on `om_advance new ns y h0 h1` >> simp[] >>
  Cases_on `ALOOKUP fs h0 = SOME (h1,h2)` >> simp[] >>
  rename1 `om_advance old ms x h0 h1 = SOME xx` >>
  rename1 `om_advance new ns y h0 h1 = SOME yy` >>
  first_x_assum (qspecl_then [`xx`,`yy`,`SUC n`] mp_tac) >>
  Cases_on `mw_load old ms new ns fs xx yy (SUC n) t` >>
  rename1 `mw_load _ _ _ _ _ _ _ _ _ = (z,prefix)` >>
  Cases_on `z` >> simp[af_valid_def] >> metis_tac[]
QED

Datatype:
  mw_verdict = MWChanged num | MWStale num | MWDone ome_out
End

Definition mw_verdict_at_def:
  mw_verdict_at v (MWChanged n) = OIEdit n /\
  mw_verdict_at v (MWStale n) = OIStale n /\
  mw_verdict_at v (MWDone out) = ome_encode v out
End

(* A source run records the first incompatible read at its historical tape
   offset, or executes the new method at its own reconstructed frame. *)
Definition mw_run_def:
  mw_run old ms new ns entry saved fs grants fuel =
    let (stage,kept) = mw_load old ms new ns fs (entry,0) (entry,0) 0 saved in
      case stage of MWEdited n => (MWChanged n,kept)
        | MWRevoked n => (MWStale n,kept)
        | MWReady x y => let (out,tape) = ome_drive new ns fs grants fuel y kept in
            (MWDone out,tape)
End

Theorem mw_run_compiles:
  om_wf w old ms entry /\ om_wf v new ns entry /\ ALL_DISTINCT (MAP FST fs) /\
  om_frame w (entry,0) = om_frame v (entry,0) ==>
  oi_run (om_compile w old ms) (om_compile v new ns) (om_frame w (entry,0)) saved fs grants fuel =
   let (out,tape) = mw_run old ms new ns entry saved fs grants fuel in (mw_verdict_at v out,tape)
Proof
  strip_tac >>
  `mw_closed w old ms` by (simp[mw_closed_def] >> metis_tac[om_advance_bound]) >>
  `mw_closed v new ns` by (simp[mw_closed_def] >> metis_tac[om_advance_bound]) >>
  `om_bound w old (entry,0) /\ om_bound v new (entry,0)` by metis_tac[ome_entry] >>
  `oi_image_ok (om_compile w old ms) (om_frame w (entry,0)) /\
   oi_image_ok (om_compile v new ns) (om_frame v (entry,0))` by metis_tac[om_compile_ok] >>
  `oi_load (om_compile w old ms) (om_compile v new ns) fs
    (om_frame w (entry,0)) (om_frame v (entry,0)) 0 saved =
   let (stage,kept) = mw_load old ms new ns fs (entry,0) (entry,0) 0 saved in
      (mw_stage_at w v stage,kept)` by (irule mw_load_compiles >> simp[]) >>
  Cases_on `mw_load old ms new ns fs (entry,0) (entry,0) 0 saved` >>
  rename1 `mw_load _ _ _ _ _ _ _ _ _ = (stage,kept)` >>
  Cases_on `stage` >> gvs[mw_run_def,mw_stage_at_def,oi_run_def,mw_verdict_at_def] >>
  rename1 `mw_load _ _ _ _ _ _ _ _ _ = (MWReady x y,kept)` >>
  qpat_x_assum `mw_load _ _ _ _ _ _ _ _ _ = _` (assume_tac o SIMP_RULE (srw_ss()) [mw_loaded]) >>
  qpat_x_assum `mw_closed v new ns`
     (assume_tac o MATCH_MP (Q.INST [`valid` |-> `om_bound v new`] ome_control_preserves) o REWRITE_RULE [mw_closed_def]) >>
  `om_bound v new y` by metis_tac[] >>
  mp_tac (Q.INST [`w` |-> `v`,`host` |-> `new`,`ms` |-> `ns`,
                  `s` |-> `y`,`hist` |-> `kept`] ome_compiled_drive) >>
  Cases_on `ome_drive new ns fs grants fuel y kept` >> simp[mw_verdict_at_def]
QED

Definition mw_live_frame_def:
  mw_live_frame (OMEValue s value) = s /\ mw_live_frame (OMEWrote s g value) = s /\
  mw_live_frame (OMEDenied s g) = s /\ mw_live_frame (OMEParked s q) = s /\
  mw_live_frame (OMEYield s) = s
End

Theorem mw_observe_frame[simp]:
  mw_live_frame (ome_observe host ms fs grants s tape) = s
Proof
  simp[ome_observe_def] >> Cases_on `om_view host ms s` >>
  simp[mw_live_frame_def] >> rw[] >> simp[mw_live_frame_def]
QED

Theorem mw_drive_bound:
  mw_closed w host ms /\ om_bound w host s /\
  ome_drive host ms fs grants fuel s pre = (out,tape) ==>
  om_bound w host (mw_live_frame out)
Proof
  strip_tac >>
  Cases_on `af_walk (ome_machine host ms) (ALOOKUP fs) fuel s` >>
  gvs[ome_drive_def] >>
  qpat_x_assum `mw_closed _ _ _`
    (assume_tac o MATCH_MP (Q.INST [`valid` |-> `om_bound w host`] ome_control_preserves) o REWRITE_RULE [mw_closed_def]) >>
  qpat_x_assum `af_walk _ _ _ _ = _` (assume_tac o MATCH_MP af_walk_sound) >>
  fs[af_run_def] >> metis_tac[]
QED

Theorem mw_run_bound:
  om_wf w new ns entry /\ mw_run old ms new ns entry saved fs grants fuel = (MWDone out,tape) ==>
  om_bound w new (mw_live_frame out)
Proof
  strip_tac >>
  `mw_closed w new ns` by metis_tac[om_advance_bound,mw_closed_def] >>
  `om_bound w new (entry,0)` by fs[om_bound_def,om_wf_def,oi_image_ok_def] >>
  Cases_on `mw_load old ms new ns fs (entry,0) (entry,0) 0 saved` >>
  rename1 `mw_load _ _ _ _ _ _ _ _ _ = (stage,kept)` >>
  Cases_on `stage` >> gvs[mw_run_def] >>
  rename1 `mw_load _ _ _ _ _ _ _ _ _ = (MWReady x y,kept)` >>
  qpat_x_assum `mw_load _ _ _ _ _ _ _ _ _ = _`
      (assume_tac o SIMP_RULE (srw_ss()) [mw_loaded]) >>
  qpat_assum `mw_closed _ _ _`
    (assume_tac o MATCH_MP (Q.INST [`valid` |-> `om_bound w new`] ome_control_preserves) o REWRITE_RULE [mw_closed_def]) >>
  `om_bound w new y` by metis_tac[] >>
  Cases_on `ome_drive new ns fs grants fuel y kept` >> gvs[] >> metis_tac[mw_drive_bound]
QED
