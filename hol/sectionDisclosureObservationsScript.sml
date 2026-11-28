Theory sectionDisclosureObservations
Ancestors sectionDisclosureInterface sectionDisclosureDialogue sectionDisclosure
  list rich_list alist pred_set option pair arithmetic

(* Slots expose the entire ordered roster, including repetitions. Membership
   only exposes its set. A caller can name an alias directly without either
   roster method. sd_at therefore supplies the public defaults at every
   missing alias, just as it does in the installed read implementation. *)
Definition sdo_fields_def:
  sdo_fields methods left right <=>
    (MEM 0 methods ==> sd_labels left = sd_labels right) /\
    (MEM 1 methods ==> set (sd_labels left) = set (sd_labels right)) /\
    (MEM 2 methods ==> !a. sd_value (sd_at left a) = sd_value (sd_at right a)) /\
    (MEM 3 methods ==> !a. sd_origin (sd_at left a) = sd_origin (sd_at right a)) /\
    (MEM 4 methods ==> !a j. ALOOKUP (sd_paths (sd_at left a)) j =
                              ALOOKUP (sd_paths (sd_at right a)) j)
End

Triviality sdo_queries:
  (!q. P q) <=>
    (!i. P (SDSlot i)) /\ (!a. P (SDMember a)) /\ (!a. P (SDReading a)) /\
    (!a. P (SDOrigin a)) /\ (!a j. P (SDStep a j))
Proof metis_tac[sd_query_nchotomy]
QED

Theorem sdo_reads_exact:
  (!q. sdi_installed methods q ==> sd_read left q = sd_read right q) <=>
    sdo_fields methods left right
Proof
  pure_rewrite_tac[BETA_RULE (Q.INST [
    `P` |-> `λq. sdi_installed methods q ==> sd_read left q = sd_read right q`] sdo_queries)] >>
  simp[sdi_installed_def,sdi_method_def,sd_read_def,sdo_fields_def,EXTENSION] >>
  metis_tac[sd_slot_ext]
QED

Theorem sdo_transcripts_exact:
  sdo_fields methods left right <=>
    !choose fuel. sdd_allowed (sdi_installed methods) choose ==>
      sdd_play fuel (sdi_installed methods) (sdi_reply world root tag left) choose [] =
      sdd_play fuel (sdi_installed methods) (sdi_reply world root tag right) choose []
Proof pure_rewrite_tac[GSYM sdi_adaptive_exact] >> metis_tac[sdo_reads_exact]
QED
