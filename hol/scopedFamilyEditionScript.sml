Theory scopedFamilyEdition
Ancestors scopedReplyFamily scopedOperationAllocation scopedOperationDispatch residentExpr
          list pair relation pred_set

(* Recover the subject from the suspended occurrence. Its binding carries
   the installed epoch; the family version only governs the evidence code.
   The actual completed child rows are the family's ordered environment. *)
Definition sfd_release_def:
  sfd_release fs (SFEdition result v cs) arrival publication stack caller binding
              slot arg answer children row back slots <=>
    SND (sod_signature (sod_name binding)) = result /\
    sod_home sod_event
      (\q row. sf_gate fs (SFEdition result v cs) q row children = SFPaid slots)
      arrival publication stack caller binding answer (sod_question caller slot binding arg)
      children row back
End

Theorem sfd_paid_admitted:
  sf_gate fs edition q row children = SFPaid slots ==> admit_row q row
Proof
  Cases_on `edition` >>
  simp[sf_gate_paid_iff,admission_exact] >> metis_tac[]
QED

(* No return permission, channel, or validity check is replaced by the family. *)
Theorem sfd_release_exact:
  sfd_release fs (SFEdition A v cs) arrival pub stack caller b slot arg ans children row back slots <=>
  SND (sod_signature (sod_name b)) = A /\
  sf_gate fs (SFEdition A v cs) (sod_question caller slot b arg) row children = SFPaid slots /\
  sod_home sod_event admit_row arrival pub stack caller b ans (sod_question caller slot b arg)
           children row back
Proof
  simp[sfd_release_def,sod_home_def] >> metis_tac[sfd_paid_admitted]
QED

(* Duplicate or rearranged grounding claims can give different labelled
   receipts. What changes the demand at a fixed occurrence is their image
   in the ground-fact table. The original row and routing receipt are reused. *)
Theorem sfd_funded_extension:
  sf_extends (SFEdition A v cs) (SFEdition A u ds) /\
  sf_require (row::children) ds = SOME new /\
  set (MAP SND old) = set (MAP SND new) /\
  sfd_release fs (SFEdition A v cs) arrival pub stack caller b slot arg ans children row back old ==>
  sfd_release fs (SFEdition A u ds) arrival pub stack caller b slot arg ans children row back new
Proof
  simp[sfd_release_exact,sf_gate_paid_iff,sf_extends_def,EXTENSION] >>
  metis_tac[]
QED

Triviality sfd_dead_binding:
  (!h. ~sod_live cut b h) ==>
  ~sfd_release fs ed cut pub stack caller b slot arg ans children row back slots /\
  ~sfd_release fs ed arrival cut stack caller b slot arg ans children row back slots
Proof Cases_on `ed` >> simp[sfd_release_def,sod_home_def]
QED

(* Reinstalling even the same handler permanently retires its old binding.
   A later edition may be fully paid at either cut in these two statements. *)
Theorem sfd_reinstalled_return:
  soa_wf s /\ s.serving site opid = SOME h /\ sod_bound h = SODBinding opid site e /\
  RTC soa_step (soa_install s site opid pre post links body) t ==>
  ~sfd_release fs ed (soa_cut t ambient) pub stack caller (sod_bound h)
      slot arg ans children row back slots /\
  ~sfd_release fs ed arrival (soa_cut t ambient) stack caller (sod_bound h)
      slot arg ans children row back slots
Proof
  strip_tac >>
  `soa_retired t site opid e` by metis_tac[soa_epoch_retired,soa_retired_forever] >>
  irule sfd_dead_binding >>
  gvs[soa_retired_def,sod_live_def,soa_cut_def,sod_site_def,sod_name_def] >> metis_tac[]
QED

Theorem sfd_withdrawn_return:
  soa_wf s /\ soa_declared s opid /\ RTC soa_step (soa_drop s opid) t ==>
  ~sfd_release fs ed (soa_cut t ambient) pub stack caller (SODBinding opid site e)
      slot arg ans children row back slots /\
  ~sfd_release fs ed arrival (soa_cut t ambient) stack caller (SODBinding opid site e)
      slot arg ans children row back slots
Proof
  strip_tac >> `~soa_declared t opid` by metis_tac[soa_withdrawn_forever] >>
  irule sfd_dead_binding >> simp[sod_live_def,soa_cut_def,sod_name_def]
QED

(* Compare the same return before and after the provider reinstalls its
   handler. Growth can relabel the obligations and leave every demanded
   ground unchanged. It still cannot make the spent binding current. *)
Theorem sfd_extension_across_reinstall:
  sf_extends (SFEdition A v cs) (SFEdition A u ds) /\
  sf_require (row::children) ds = SOME new /\ set (MAP SND old) = set (MAP SND new) /\
  soa_wf s /\ s.serving site opid = SOME h /\ sod_bound h = SODBinding opid site e /\
  RTC soa_step (soa_install s site opid pre post links body) t /\
  sfd_release fs (SFEdition A v cs) (soa_cut s ambient) pub stack caller
              (sod_bound h) slot arg ans children row back old ==>
  sf_gate fs (SFEdition A u ds) (sod_question caller slot (sod_bound h) arg) row children = SFPaid new /\
  sfd_release fs (SFEdition A u ds) (soa_cut s ambient) pub stack caller
              (sod_bound h) slot arg ans children row back new /\
  ~sfd_release fs (SFEdition A u ds) (soa_cut t ambient) pub stack caller
              (sod_bound h) slot arg ans children row back new
Proof
  strip_tac >>
  `sfd_release fs (SFEdition A u ds) (soa_cut s ambient) pub stack caller
              (sod_bound h) slot arg ans children row back new` by metis_tac[sfd_funded_extension] >>
  metis_tac[sfd_release_exact,sfd_reinstalled_return]
QED
