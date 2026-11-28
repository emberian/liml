Theory sectionAttenuationAuthority
Ancestors sectionAttenuation sectionAttenuationRoster sectionDisclosureDialogue sectionDisclosureInterface sectionDisclosure list rich_list alist option pair arithmetic

Definition saa_agree_def:
  saa_agree methods left right <=>
    !q. sdi_installed methods q ==> sd_read left q = sd_read right q
End

(* Validation of a source alias can use direct membership or the ordered
   slot interface. Slot equality includes the end of the finite roster. *)
Theorem saa_member_from_roster:
  saa_agree methods left right /\ (MEM 1 methods \/ MEM 0 methods) ==>
  (MEM a (sd_labels left) <=> MEM a (sd_labels right))
Proof
  rw[saa_agree_def]
  >- (first_x_assum (qspec_then `SDMember a` mp_tac) >>
      simp[sdi_installed_def,sdi_method_def,sd_read_def]) >>
  `sd_labels left = sd_labels right` suffices_by simp[] >>
  irule sd_slot_ext >> gen_tac >>
  first_x_assum (qspec_then `SDSlot i` mp_tac) >>
  simp[sdi_installed_def,sdi_method_def,sd_read_def]
QED

Triviality saa_hidden_binding:
  ~MEM 0 methods /\ ~MEM 1 methods ==>
  saa_agree methods [] [(a,SDRow 0 NONE [])]
Proof
  simp[saa_agree_def] >> strip_tac >> Cases >>
  simp[sdi_installed_def,sdi_method_def,sd_read_def,sd_labels_def,sd_at_def,ALOOKUP_def] >>
  rw[] >> simp[sd_value_def,sd_origin_def,sd_paths_def]
QED

Theorem saa_membership_exact:
  (!left right a. saa_agree methods left right ==>
      (MEM a (sd_labels left) <=> MEM a (sd_labels right))) <=>
  MEM 0 methods \/ MEM 1 methods
Proof
  eq_tac >> strip_tac
  >- (CCONTR_TAC >> gvs[] >>
      first_x_assum (qspecl_then [`[]`,`[(0,SDRow 0 NONE [])]`,`0`] mp_tac) >>
      simp[saa_hidden_binding,sd_labels_def]) >>
  metis_tac[saa_member_from_roster]
QED

(* Reading, handle and step have independent authorities, including at a
   known existing alias. Roster access alone cannot distinguish these rows. *)
Theorem saa_one_row:
  saa_agree methods [(a,SDRow v h xs)] [(a,SDRow v' h' ys)] <=>
    (MEM 2 methods ==> v = v') /\
    (MEM 3 methods ==> h = h') /\
    (MEM 4 methods ==> !i. ALOOKUP xs i = ALOOKUP ys i)
Proof
  simp[saa_agree_def] >> eq_tac
  >- (strip_tac >> rpt conj_tac
      >- (first_x_assum (qspec_then `SDReading a` mp_tac) >>
          simp[sdi_installed_def,sdi_method_def,sd_read_def,sd_at_def,ALOOKUP_def,sd_value_def])
      >- (first_x_assum (qspec_then `SDOrigin a` mp_tac) >>
          simp[sdi_installed_def,sdi_method_def,sd_read_def,sd_at_def,ALOOKUP_def,sd_origin_def]) >>
      rpt strip_tac >> first_x_assum (qspec_then `SDStep a i` mp_tac) >>
      simp[sdi_installed_def,sdi_method_def,sd_read_def,sd_at_def,ALOOKUP_def,sd_paths_def]) >>
  strip_tac >> Cases >>
  simp[sdi_installed_def,sdi_method_def,sd_read_def,sd_labels_def,sd_at_def,ALOOKUP_def] >>
  rw[] >> simp[sd_value_def,sd_origin_def,sd_paths_def]
QED

Theorem saa_public_dialogues:
  saa_agree methods left right <=>
  !choose fuel. sdd_allowed (sdi_installed methods) choose ==>
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag left) choose [] =
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag right) choose []
Proof simp[saa_agree_def,sdi_adaptive_exact]
QED

(* An installation refusal remains observable to a subscriber. On success
   the subscriber may run any finite adaptive dialogue at its child root. *)
Definition saa_observe_def:
  saa_observe world root tag methods choose fuel result =
    OPTION_MAP (λrows. sdd_play fuel (sdi_installed methods)
                                  (sdi_reply world root tag rows) choose []) result
End

Triviality saa_step_method:
  sdi_method (sat_step_query a hop) = 4
Proof Cases_on `hop` >> simp[sdi_method_def,sat_step_query_def]
QED

(* This is exact even when several child indices consult the same parent
   index. Offsets and aliases affect the calls; only their methods determine
   whether the parent installation authorizes making them. *)
Theorem saa_field_authority:
  sat_rule_authorized methods rule <=>
  EVERY (sdi_installed methods) (sat_fields rule)
Proof
  Cases_on `rule` >> Cases_on `b` >> Cases_on `o'` >> Cases_on `l` >>
  simp[sat_rule_authorized_def,sat_fields_def,sdi_method_def,sdi_installed_def,
       EVERY_APPEND,EVERY_MEM,MEM_MAP,PULL_EXISTS,saa_step_method] >> metis_tac[saa_step_method,sdi_method_def]
QED

Triviality saa_front_authorized:
  sat_authorized methods rules ==> EVERY (sdi_installed methods) (sat_front methods rows rules)
Proof
  simp[sat_authorized_def] >> strip_tac >>
  Cases_on `rules = []` >> simp[sat_front_def,sar_slots_empty] >>
  Cases_on `MEM 1 methods` >>
  simp[sar_slots_def,EVERY_MEM,MEM_MAP,PULL_EXISTS,sdi_installed_def,sdi_method_def] >>
  metis_tac[]
QED

Triviality saa_all_fields:
  EVERY (sdi_installed methods) (FLAT (MAP sat_fields rules)) <=>
    EVERY (sat_rule_authorized methods) rules
Proof Induct_on `rules` >> simp[EVERY_APPEND,saa_field_authority]
QED

Triviality saa_slot_required:
  rules <> [] /\ ~MEM 1 methods ==> MEM (SDSlot 0) (sat_front methods [] rules)
Proof
  Cases_on `rules` >>
  simp[sat_front_def,sar_slots_def,sar_depth_def,sd_labels_def,MEM_COUNT_LIST,MEM_MAP]
QED

(* Check all declared fields even when some particular parent will refuse
   during roster validation. Conversely, the empty parent witnesses the need
   for a roster method at the very first requested source. *)
Theorem saa_plan_exact:
  sat_authorized methods rules <=>
  !rows. EVERY (sdi_installed methods)
           (sat_front methods rows rules ++ FLAT (MAP sat_fields rules))
Proof
  simp[EVERY_APPEND,saa_all_fields] >> eq_tac >> strip_tac
  >- metis_tac[saa_front_authorized,sat_authorized_def] >>
  simp[sat_authorized_def] >> strip_tac >> Cases_on `MEM 1 methods` >> simp[] >>
  first_x_assum (qspec_then `[]` mp_tac) >> simp[EVERY_MEM] >>
  metis_tac[saa_slot_required,sdi_installed_def,sdi_method_def]
QED

Theorem sat_trace_installed:
  EVERY (sdi_installed methods) (sat_trace methods rows rules)
Proof
  Cases_on `sat_valid methods rules` >> simp[sat_trace_def,EVERY_APPEND] >>
  fs[sat_valid_def] >> simp[saa_front_authorized] >>
  Cases_on `sat_known rows rules` >> simp[EVERY_MEM,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
  fs[sat_authorized_def,EVERY_MEM] >> metis_tac[saa_field_authority,EVERY_MEM]
QED

Theorem saa_full_authority:
  sat_valid [0;1;2;3;4] rules <=>
      ALL_DISTINCT (MAP sat_name rules) /\ EVERY sat_keyed rules
Proof
  simp[sat_valid_def,sat_authorized_def,saa_field_authority,EVERY_MEM,sdi_all_methods]
QED

Theorem saa_public_apply:
  saa_agree methods left right ==>
    sat_apply methods left rules = sat_apply methods right rules /\
    sat_trace methods left rules = sat_trace methods right rules
Proof
  strip_tac >> irule sat_replay >> fs[saa_agree_def,EVERY_MEM] >>
  metis_tac[sat_trace_installed,EVERY_MEM]
QED

(* A distinguishing result, including a refusal, costs an actual installed
   parent question on the left run. That one question already separates the
   sources even if the original client found it only after many calls. *)
Theorem saa_parent_separator:
  sat_apply methods left rules <> sat_apply methods right rules \/
  sat_trace methods left rules <> sat_trace methods right rules ==>
  ?q. MEM q (sat_trace methods left rules) /\ sdi_installed methods q /\
      sd_read left q <> sd_read right q
Proof
  strip_tac >> CCONTR_TAC >>
  `EVERY (λq. sd_read left q = sd_read right q) (sat_trace methods left rules)`
    by (simp[EVERY_MEM] >> metis_tac[EVERY_MEM,sat_trace_installed]) >>
  drule sat_replay >> simp[]
QED

(* Parents may be distinguished only through installed methods. A refusal
   is carried through the chain, while each accepted child becomes the
   complete public input to the next receiver. *)
Definition saa_subpublish_def:
  saa_subpublish [] result = result /\
  saa_subpublish ((methods,rules)::more) result =
    saa_subpublish more (OPTION_BIND result (λrows. sat_apply methods rows rules))
End

Theorem saa_transitive_dialogues:
  (!choose fuel. sdd_allowed (sdi_installed methods) choose ==>
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag left) choose [] =
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag right) choose []) ==>
  saa_observe world' root' tag' methods' subscriber budget
    (saa_subpublish more (sat_apply methods left rules)) =
  saa_observe world' root' tag' methods' subscriber budget
    (saa_subpublish more (sat_apply methods right rules))
Proof
  pure_rewrite_tac[GSYM saa_public_dialogues] >> strip_tac >>
  `sat_apply methods left rules = sat_apply methods right rules` by metis_tac[saa_public_apply] >>
  simp[]
QED

Theorem saa_chain_separator:
  saa_observe world root tag methods' subscriber budget
    (saa_subpublish more (sat_apply methods left rules)) <>
  saa_observe world root tag methods' subscriber budget
    (saa_subpublish more (sat_apply methods right rules)) ==>
  ?q. MEM q (sat_trace methods left rules) /\ sdi_installed methods q /\
      sd_read left q <> sd_read right q
Proof metis_tac[saa_parent_separator]
QED
