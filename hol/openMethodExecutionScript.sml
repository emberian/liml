Theory openMethodExecution
Ancestors
  openMethod openImageExecution openImageReplay frontierReplay frontierCheckpoint
  openImage alist list sum option arithmetic pair

(* The source machine carries (caller site, method slot) through each answer.
   Its interpreter never fetches compiled instructions or uses flat addresses. *)
Datatype:
  ome_out = OMEValue (num # num) num | OMEWrote (num # num) num num
   | OMEDenied (num # num) num | OMEParked (num # num) num | OMEYield (num # num)
End

Definition ome_encode_def:
  ome_encode w (OMEValue s v) = OIValue (om_frame w s) v /\
  ome_encode w (OMEWrote s g v) = OIWrote (om_frame w s) g v /\
  ome_encode w (OMEDenied s g) = OIDenied (om_frame w s) g /\
  ome_encode w (OMEParked s q) = OIParked (om_frame w s) q /\
  ome_encode w (OMEYield s) = OIYield (om_frame w s)
End

Definition ome_machine_def:
  ome_machine host methods s =
    case om_ask host methods s of NONE => INL ()
      | SOME (q,k) => INR (q,λ(a:num,b:bool). k a)
End

Definition ome_observe_def:
  ome_observe host methods fs grants s tape =
    case om_view host methods s of
    | OMStop b g c => OMEValue s (oi_eval b g c tape)
    | OMPut key b g c => if MEM key grants then OMEWrote s key (oi_eval b g c tape)
                         else OMEDenied s key
    | OMRead q cs fallback =>
        if IS_SOME (ALOOKUP fs q) then OMEYield s else OMEParked s q
End

Definition ome_drive_def:
  ome_drive host methods fs grants fuel s hist =
    let (extra,t) = af_walk (ome_machine host methods) (ALOOKUP fs) fuel s in
       (ome_observe host methods fs grants t (hist ++ extra),hist ++ extra)
End

Theorem ome_control_step:
  af_next (ome_machine host methods) s q (a,b) = om_advance host methods s q a
Proof
  simp[ome_machine_def,af_next_def,om_advance_def] >>
  Cases_on `om_ask host methods s` >> simp[] >> PairCases_on `x` >> simp[]
QED

Theorem ome_current_observation:
  om_bound w host s ==>
  oix_observe (om_compile w host ms) fs grants (om_frame w s) tape =
    ome_encode w (ome_observe host ms fs grants s tape)
Proof
  strip_tac >> simp[oix_observe_node,om_compile_fetch,ome_observe_def] >>
  Cases_on `om_view host ms s` >> simp[om_emit_def,ome_encode_def] >>
  rw[] >> simp[ome_encode_def]
QED

Theorem ome_current_transition:
  om_bound w host s ==>
  af_transition (oix_machine (om_compile w host ms)) (ALOOKUP fs) (om_frame w s) =
    OPTION_MAP (λ(e,t). (e,om_frame w t))
               (af_transition (ome_machine host ms) (ALOOKUP fs) s)
Proof
  strip_tac >>
  simp[oix_machine_def,ome_machine_def,om_ask_def,af_transition_def,om_compile_fetch] >>
  Cases_on `om_view host ms s` >> simp[om_emit_def] >>
  BasicProvers.every_case_tac >> gvs[om_next_targets] >> Cases_on `x` >> simp[]
QED

(* Generic induction on a source invariant. The instantiated compiler theorem
   below discharges closure once, for any well-formed caller and method table. *)
Theorem ome_control_preserves:
  (!s q a t. valid s /\ om_advance host ms s q a = SOME t ==> valid t) ==>
  !tape s t. valid s /\ af_control (ome_machine host ms) s tape = SOME t ==> valid t
Proof
  strip_tac >> Induct >> simp[af_control_def] >> gen_tac >> PairCases_on `h` >>
  rpt gen_tac >> simp[af_control_def,ome_control_step] >>
  Cases_on `om_advance host ms s h0 h1` >> simp[] >> metis_tac[]
QED

Theorem ome_pc_simulates:
  (!s q a t. om_bound w host s /\ om_advance host ms s q a = SOME t ==> om_bound w host t) ==>
  !tape s. om_bound w host s ==>
  oi_pc (om_compile w host ms) (om_frame w s) tape =
    OPTION_MAP (om_frame w) (af_control (ome_machine host ms) s tape)
Proof
  strip_tac >> Induct >> simp[af_control_def,oi_pc_def] >> gen_tac >> PairCases_on `h` >>
  rpt strip_tac >> simp[af_control_def,oi_pc_def,om_advance_correct,ome_control_step] >>
  Cases_on `om_advance host ms s h0 h1` >> simp[] >> metis_tac[]
QED

Theorem ome_walk_simulates:
  (!s q a t. om_bound w host s /\ om_advance host ms s q a = SOME t ==> om_bound w host t) ==>
  !fuel s. om_bound w host s ==>
  af_walk (oix_machine (om_compile w host ms)) (ALOOKUP fs) fuel (om_frame w s) =
    let (extra,t) = af_walk (ome_machine host ms) (ALOOKUP fs) fuel s in
      (extra,om_frame w t)
Proof
  strip_tac >> Induct >> simp[af_walk_def] >>
  rpt strip_tac >> simp[ome_current_transition] >>
  Cases_on `af_transition (ome_machine host ms) (ALOOKUP fs) s` >> simp[] >>
  Cases_on `x` >> rename1 `af_transition _ _ s = SOME (event,next)` >>
  `om_bound w host next` by
    (PairCases_on `event` >> metis_tac[af_transition_iff,ome_control_step]) >>
  Cases_on `af_walk (ome_machine host ms) (ALOOKUP fs) fuel next` >> simp[]
QED

Theorem ome_drive_simulates:
  (!s q a t. om_bound w host s /\ om_advance host ms s q a = SOME t ==> om_bound w host t) /\
  om_bound w host s ==>
  oi_drive (om_compile w host ms) fs grants fuel (om_frame w s) hist =
    let (result,tape) = ome_drive host ms fs grants fuel s hist in (ome_encode w result,tape)
Proof
  strip_tac >>
  qpat_x_assum `!s q a t. _` (fn h =>
    assume_tac (MATCH_MP ome_walk_simulates h) >>
    assume_tac (MATCH_MP (Q.INST [`valid` |-> `om_bound w host`] ome_control_preserves) h)) >>
  simp[Once oix_drive,ome_drive_def] >>
  Cases_on `af_walk (ome_machine host ms) (ALOOKUP fs) fuel s` >>
  rename1 `af_walk _ _ _ _ = (extra,t)` >>
  drule af_walk_sound >> simp[af_run_def] >> strip_tac >>
  `om_bound w host t` by metis_tac[] >> simp[ome_current_observation]
QED

(* Re-budgeting at an interior frame retains the full prefix, which can
   affect later return values or writes through the affine clock observer. *)
Theorem ome_split_fuel:
  af_walk (ome_machine host ms) (ALOOKUP fs) n s = (pre,t) ==>
  ome_drive host ms fs grants (n+m) s hist =
  ome_drive host ms fs grants m t (hist ++ pre)
Proof
  strip_tac >> simp[ome_drive_def,Once af_walk_add] >>
  Cases_on `af_walk (ome_machine host ms) (ALOOKUP fs) m t` >> simp[APPEND_ASSOC]
QED

Theorem ome_answer:
  om_ask host ms s = SOME (q,next) /\ ALOOKUP fs q = SOME (a,b) ==>
  ome_drive host ms fs grants (SUC fuel) s hist =
  ome_drive host ms fs grants fuel (next a) (hist ++ [(q,a,b)])
Proof
  strip_tac >>
  `af_walk (ome_machine host ms) (ALOOKUP fs) 1 s = ([(q,a,b)],next a)` by
    (once_rewrite_tac[ONE] >> simp[af_walk_def,af_transition_def,ome_machine_def]) >>
  drule ome_split_fuel >> disch_then (qspec_then `fuel` mp_tac) >> simp[ADD1]
QED

Definition ome_prefix_def:
  ome_prefix old om s new nm t fs tape u v <=>
    af_control (ome_machine old om) s tape = SOME u /\
    af_control (ome_machine new nm) t tape = SOME v /\ af_valid (ALOOKUP fs) tape
End

Theorem ome_replay_exact:
  (!f q a g. om_bound w host f /\ om_advance host ms f q a = SOME g ==> om_bound w host g) /\
  (!f q a g. om_bound w' host' f /\ om_advance host' ms' f q a = SOME g ==> om_bound w' host' g) /\
  om_bound w host s /\ om_bound w' host' t ==>
  ((oi_load (om_compile w host ms) (om_compile w' host' ms') fs
       (om_frame w s) (om_frame w' t) n tape = (OILoaded p r,tape)) <=>
   ?u v. ome_prefix host ms s host' ms' t fs tape u v /\
         p = om_frame w u /\ r = om_frame w' v)
Proof
  strip_tac >>
  qpat_x_assum `!f q a g. om_bound w host f /\ _ ==> _` (assume_tac o MATCH_MP ome_pc_simulates) >>
  qpat_x_assum `!f q a g. om_bound w' host' f /\ _ ==> _` (assume_tac o MATCH_MP ome_pc_simulates) >>
  simp[oe_loaded,ome_prefix_def] >>
  Cases_on `af_control (ome_machine host ms) s tape` >>
  Cases_on `af_control (ome_machine host' ms') t tape` >> simp[EQ_SYM_EQ] >> metis_tac[]
QED

Theorem ome_entry:
  om_wf w host ms entry ==> om_bound w host (entry,0)
Proof simp[om_wf_def,om_bound_def,oi_image_ok_def]
QED

Theorem ome_compiled_drive:
  om_wf w host ms entry /\ om_bound w host s ==>
  oi_drive (om_compile w host ms) fs grants fuel (om_frame w s) hist =
    let (result,tape) = ome_drive host ms fs grants fuel s hist in (ome_encode w result,tape)
Proof strip_tac >> irule ome_drive_simulates >> metis_tac[om_advance_bound]
QED

(* A revised host or provider changes the questions at future method slots.
   Only the consumed prefix must still parse at both sources and pass today's
   addressed facts. After it does, all fresh work runs in the revised method.
   Packet 27 has one entry word; using the same numeric entry is explicit. *)
Theorem ome_revised_run:
  om_wf w old om i /\ om_wf v new nm j /\
  om_frame w (i,0) = om_frame v (j,0) /\ ALL_DISTINCT (MAP FST fs) /\
  ome_prefix old om (i,0) new nm (j,0) fs tape s t ==>
  oi_run (om_compile w old om) (om_compile v new nm) (om_frame w (i,0))
      tape fs grants fuel =
    let (result,kept) = ome_drive new nm fs grants fuel t tape in (ome_encode v result,kept)
Proof
  strip_tac >>
  `!f q a g. om_bound w old f /\ om_advance old om f q a = SOME g ==> om_bound w old g`
    by metis_tac[om_advance_bound] >>
  `!f q a g. om_bound v new f /\ om_advance new nm f q a = SOME g ==> om_bound v new g`
    by metis_tac[om_advance_bound] >>
  `om_bound w old (i,0) /\ om_bound v new (j,0)` by metis_tac[ome_entry] >>
  qpat_x_assum `!f q a g. om_bound w old f /\ _ ==> _`
    (assume_tac o MATCH_MP ome_pc_simulates) >>
  qpat_x_assum `!f q a g. om_bound v new f /\ _ ==> _` (fn h =>
    assume_tac (MATCH_MP (Q.INST [`valid` |-> `om_bound v new`] ome_control_preserves) h) >>
    assume_tac (MATCH_MP ome_pc_simulates h)) >>
  fs[ome_prefix_def] >>
  `om_bound v new t` by metis_tac[] >>
  `oi_load (om_compile w old om) (om_compile v new nm) fs
       (om_frame w (i,0)) (om_frame v (j,0)) 0 tape =
       (OILoaded (om_frame w s) (om_frame v t),tape)` by simp[oe_loaded] >>
  `oi_image_ok (om_compile w old om) (om_frame w (i,0)) /\
   oi_image_ok (om_compile v new nm) (om_frame v (j,0))` by metis_tac[om_compile_ok] >>
  `oi_drive (om_compile v new nm) fs grants fuel (om_frame v t) tape =
     (let (result,kept) = ome_drive new nm fs grants fuel t tape in (ome_encode v result,kept))`
     by metis_tac[ome_compiled_drive] >>
  qpat_x_assum `om_frame w _ = om_frame v _`
    (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq]) >> rewrite_tac[eq]) >>
  simp[oi_run_def]
QED

Theorem ome_revised_wake:
  om_wf w old om i /\ om_wf v new nm j /\
  om_frame w (i,0) = om_frame v (j,0) /\ ALL_DISTINCT (MAP FST fs) /\
  ome_prefix old om (i,0) new nm (j,0) fs tape s t /\
  om_ask new nm t = SOME (q,next) /\ ALOOKUP fs q = SOME (a,b) ==>
  oi_run (om_compile w old om) (om_compile v new nm) (om_frame w (i,0))
       tape fs grants (SUC fuel) =
    let (result,kept) = ome_drive new nm fs grants fuel (next a) (tape ++ [(q,a,b)]) in
      (ome_encode v result,kept)
Proof
  strip_tac >>
  drule_all ome_revised_run >> disch_then (qspecl_then [`grants`,`SUC fuel`] assume_tac) >>
  `ome_drive new nm fs grants (SUC fuel) t tape =
   ome_drive new nm fs grants fuel (next a) (tape ++ [(q,a,b)])` by metis_tac[ome_answer] >>
  gvs[]

QED
