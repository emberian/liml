Theory fieldRegraftExecution
Ancestors requestMoveExecution vatTranslation vatWire fieldRegraftService fieldRegraftFlight
          fieldRegraftWords fieldRegraftArchive fieldRegraftWalk fieldRegraftDebts fieldRegraftFusion
          dependentFrameDemand replyProtocol replyProtocolService
          list pred_set

Theorem translated_frg_words:
  AppReturns (LIST_TYPE NUM (36::input)) vat_wire_v (LIST_TYPE NUM out) <=>
  frg_wire input = out
Proof simp[worker_returns_exact,vat_wire_def]
QED

Theorem translated_frg_packet:
  frg_issued flight /\ frg_issued target ==>
  (AppReturns (LIST_TYPE NUM (36::frg_packet hist fs prog a past p flight b q target))
     vat_wire_v (LIST_TYPE NUM out) <=>
   frg_serve hist fs prog a past p flight b q target = out)
Proof simp[translated_frg_words,frg_wire_def,frg_wire_packet]
QED

Theorem translated_frg_exact:
  out <> [2] ==>
  (AppReturns (LIST_TYPE NUM (36::input)) vat_wire_v (LIST_TYPE NUM out) <=>
   ?hist fs prog a past p flight b q target.
     frg_issued flight /\ frg_issued target /\
     input = frg_packet hist fs prog a past p flight b q target /\
     frg_serve hist fs prog a past p flight b q target = out)
Proof simp[translated_frg_words,frg_wire_def,frg_wire_exact]
QED

(* Every field in the transported prefix has a corresponding field on the
   destination walk. An ordinary operation-32 call on the emitted prefix
   reproduces the entire post-regraft response, including its continuation. *)
Triviality frg_fields_reopen:
  frg_serve hist fs prog a past p flight b q target = 40::payload ==>
  ?ys. LENGTH ys = LENGTH past /\
       payload = LENGTH ys :: (ys ++ rp_wire (rp_packet fs [] (rp_archive b ys q target)))
Proof
  simp[frg_serve_success_iff] >> strip_tac >>
  qexists_tac `ys` >>
  `set more SUBSET set fs` by fs[SUBSET_DEF] >>
  `rp_resume fs [] b ys q target = rp_present H ws fs b ys q target s`
    by metis_tac[frg_resume_funded,APPEND_NIL] >>
  simp[rp_packet_decodes] >> metis_tac[frw_moved_sound]
QED

Theorem translated_frg_reopens_fields:
  frg_issued flight /\ frg_issued target /\
  AppReturns (LIST_TYPE NUM (36::frg_packet hist fs prog a past p flight b q target))
    vat_wire_v (LIST_TYPE NUM (40::payload)) ==>
  ?ys reply. LENGTH ys = LENGTH past /\ payload = LENGTH ys :: (ys ++ reply) /\
    AppReturns (LIST_TYPE NUM (32::rp_packet fs [] (rp_archive b ys q target)))
      vat_wire_v (LIST_TYPE NUM reply)
Proof
  strip_tac >>
  `frg_serve hist fs prog a past p flight b q target = 40::payload`
    by metis_tac[translated_frg_packet] >>
  drule frg_fields_reopen >> strip_tac >>
  qexistsl_tac [`ys`,`rp_wire (rp_packet fs [] (rp_archive b ys q target))`] >>
  simp[worker_returns_exact,vat_wire_def]
QED

Triviality frg_checked_archive:
  frg_flight flight a = SOME (G,env,origin,r,need) ==> frg_issued flight
Proof simp[frg_flight_exact,frg_issued_exact] >> metis_tac[]
QED

(* The archived and receiving cuts may each lack ground evidence. A
   returned checkpoint exists for these repair batches exactly when each
   cut's own batch covers its deficit. *)
Theorem translated_frg_two_repairs:
  frg_flight flight a = SOME (G,env,origin,r,need) /\ rp_check_code G p /\
  frg_path env p past = SOME (T,oldSupport) /\
  frg_flight target b = SOME (H,ws,origin,s,more) /\ rp_check_code H q /\
  frw_walk prog 0 r s (p,env) (q,ws) past = FRWMoved ys derived /\
  frg_path ws q ys = SOME (openQ,targetSupport) ==>
  (AppReturns (LIST_TYPE NUM (36::frg_packet (oldBatch ++ oldCut) (newBatch ++ newCut)
                   prog a past p flight b q target)) vat_wire_v
              (LIST_TYPE NUM (frg_success ys (rp_resume (newBatch ++ newCut) [] b ys q target))) <=>
   set (df_missing oldCut (need ++ oldSupport)) SUBSET set oldBatch /\
   set (df_missing newCut (more ++ targetSupport)) SUBSET set newBatch)
Proof
  strip_tac >>
  `frg_issued flight /\ frg_issued target` by metis_tac[frg_checked_archive] >>
  simp[translated_frg_packet] >> irule frg_two_least_repairs >> metis_tac[]
QED

(* When the two maps observe only their respective shores, a successful
   open intermediate checkpoint can be eliminated at every final cut.
   This compares all actual return words, including later debt reports. *)
Theorem translated_frg_fusion:
  frg_issued fa /\ frg_issued fb /\ frg_issued fc /\
  frc_uses frc_source p /\ frc_uses frc_destination q /\
  AppReturns (LIST_TYPE NUM (36::frg_packet hist middle p a xs pa fa b pb fb))
    vat_wire_v (LIST_TYPE NUM (frg_success ys (8::words))) ==>
  !fs out.
    (AppReturns (LIST_TYPE NUM (36::frg_packet hist fs (DCPThen p q) a xs pa fa c pc fc))
       vat_wire_v (LIST_TYPE NUM out) <=>
     AppReturns (LIST_TYPE NUM (36::frg_packet middle fs q b ys pb fb c pc fc))
       vat_wire_v (LIST_TYPE NUM out))
Proof simp[translated_frg_words] >> metis_tac[frf_wire_then]
QED
