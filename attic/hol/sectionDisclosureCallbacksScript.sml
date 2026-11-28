Theory sectionDisclosureCallbacks
Ancestors sectionDisclosureSecurity sectionDisclosureInterface sectionDisclosureObservations
  observationJointDialogue sectionDisclosureGrant sectionDisclosureBit sectionDisclosure sum combin list option pair arithmetic

Datatype:
  sda_call = SDDetails num | SDAction num
End

(* External replies may include a visible effect, refusal or suspension.
   The application can consult its state and the entire public history. *)
Definition sda_installed_def:
  sda_installed reads calls (INL q) = reads q /\
  sda_installed reads calls (INR (call:sda_call)) = calls call
End
Definition sda_step_def:
  sda_step read app state past (INL q) = (INL (read q),state) /\
  sda_step read app state past (INR call) =
    let result = app state past call in (INR (FST result),SND result)
End
Definition sda_run_def:
  sda_run 0 installed read app state choose past = ([],state) /\
  sda_run (SUC n) installed read app state choose past =
    case choose past of NONE => ([],state)
    | SOME q => if installed q then
        let result = sda_step read app state past q ;
            event = (q,FST result)
        in ojd_cons event
             (sda_run n installed read app (SND result) choose (past ++ [event]))
      else ([],state)
End
Definition sda_compatible_def:
  sda_compatible related calls left right <=>
    !s t past call. related s t /\ calls call ==>
      FST (left s past call) = FST (right t past call) /\
      related (SND (left s past call)) (SND (right t past call))
End

Theorem sda_same_app:
  sda_compatible (=) calls app app
Proof simp[sda_compatible_def]
QED

Triviality sda_preserved:
  (!q. reads q ==> read q = see q) /\ sda_compatible related calls left right ==>
  !s t past q. related s t /\ sda_installed reads calls q ==>
    FST (sda_step read left s past q) = FST (sda_step see right t past q) /\
    related (SND (sda_step read left s past q)) (SND (sda_step see right t past q))
Proof
  simp[sda_compatible_def] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> Cases_on `q` >> simp[sda_installed_def,sda_step_def]
QED

Triviality sda_log:
  FST (ojd_cons e z) = e::FST z /\ SND (ojd_cons e z) = SND z
Proof Cases_on `z` >> simp[ojd_cons_def]
QED

Theorem sda_bisimulation:
  (!q. reads q ==> read q = see q) /\ sda_compatible related calls left right ==>
  !fuel past s t. related s t ==>
    let a = sda_run fuel (sda_installed reads calls) read left s choose past ;
        b = sda_run fuel (sda_installed reads calls) see right t choose past
    in FST a = FST b /\ related (SND a) (SND b)
Proof
  strip_tac >> Induct >> simp[sda_run_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `choose past` >> simp[] >>
  Cases_on `sda_installed reads calls x` >> simp[] >>
  `FST (sda_step read left s past x) = FST (sda_step see right t past x) /\
   related (SND (sda_step read left s past x)) (SND (sda_step see right t past x))`
    by metis_tac[sda_preserved] >>
  simp[sda_log] >> metis_tac[]
QED

Triviality sda_single_read:
  FST (sda_run 1 (sda_installed reads calls) read app s (K (SOME (INL q))) []) =
    if reads q then [(INL q,INL (read q))] else []
Proof once_rewrite_tac[ONE] >> simp[sda_run_def,sda_installed_def,sda_step_def,ojd_cons_def] >>
  Cases_on `reads q` >> simp[]
QED

Theorem sda_section_exact:
  related s t /\ sda_compatible related calls lapp rapp ==>
  ((!q. reads q ==> read q = see q) <=>
   !choose fuel.
     FST (sda_run fuel (sda_installed reads calls) read lapp s choose []) =
     FST (sda_run fuel (sda_installed reads calls) see rapp t choose []))
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> metis_tac[SIMP_RULE (srw_ss()) [LET_THM] sda_bisimulation]) >>
  strip_tac >> rpt strip_tac >>
  first_x_assum (qspecl_then [`K (SOME (INL q))`,`1`] mp_tac) >>
  simp[sda_single_read]
QED

Theorem sda_private_exact:
  ALL_DISTINCT (MAP sdc_name grants) /\ EVERY sdo_grant_keys grants /\
  related s t /\ sda_compatible related calls lapp rapp ==>
  (EVERY (sds_tests methods left lp right rp) grants <=>
   !choose fuel.
    FST (sda_run fuel (sda_installed (sdi_installed methods) calls)
         (sdi_reply world root tag (sdc_view left lp grants)) lapp s choose []) =
    FST (sda_run fuel (sda_installed (sdi_installed methods) calls)
         (sdi_reply world root tag (sdc_view right rp grants)) rapp t choose []))
Proof
  strip_tac >>
  `EVERY (sds_tests methods left lp right rp) grants <=>
     !q. sdi_installed methods q ==>
         sdi_reply world root tag (sdc_view left lp grants) q =
         sdi_reply world root tag (sdc_view right rp grants) q`
    by (simp[sdi_reply_def,sdo_reads_exact] >> metis_tac[sds_physical_exact]) >>
  metis_tac[sda_section_exact]
QED

(* The act method first reads a nonzero code, then requests the receiver's
   app-action. Both snapshots carry the same positive bit. An application
   that reads the private token can nevertheless distinguish them. *)
Definition sda_example_view_def:
  sda_example_view tok =
    sdc_view (K (SOME [(T,tok:num)])) (K (NONE:(num # num) list option))
             [SDGrant 7 0 T NONE []]
End
Definition sda_example_act_def:
  sda_example_act [] = SOME (INL (SDReading 7)) /\
  sda_example_act (event::rest) =
    case event of (INL (SDReading alias), INL (SDNat code)) =>
        if rest = [] /\ alias = 7 /\ code <> 0 then SOME (INR (SDAction 7))
        else NONE
      | _ => NONE
End
Definition sda_example_app_def:
  sda_example_app tok (s:unit) past call =
    (SDLocal T (if sdc_holds (SOME [(T,tok:num)]) 0 then 1 else 0),s)
End

Theorem sda_external_leak:
  sda_example_view 0 = sda_example_view 1 /\
  FST (sda_run 2 (sda_installed (K T) (K T)) (sd_read (sda_example_view 0))
        (sda_example_app 0) () sda_example_act []) <>
  FST (sda_run 2 (sda_installed (K T) (K T)) (sd_read (sda_example_view 1))
        (sda_example_app 1) () sda_example_act [])
Proof EVAL_TAC
QED
