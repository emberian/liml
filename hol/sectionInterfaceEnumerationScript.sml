Theory sectionInterfaceEnumeration
Ancestors sectionInterfaceRelease sectionViewWire sectionDisclosureInterface sectionDisclosureDialogue sectionDisclosure
  list rich_list alist pair arithmetic option combin

Definition sie_table_def:
  sie_table alias steps = [(alias,SDRow 1 NONE steps)]
End

(* A point query names at most one sparse index. Use a fresh number above
   every queried index, regardless of the other aliases in the dialogue. *)
Definition sie_index_def:
  sie_index (SDStep a i) = i /\ sie_index (SDSlot i) = 0 /\
  sie_index (SDMember a) = 0 /\ sie_index (SDOrigin a) = 0 /\ sie_index (SDReading a) = 0
End
Definition sie_fresh_def:
  sie_fresh qs = SUC (MAX_LIST (MAP sie_index qs))
End

Theorem sie_fresh_unasked:
  ~MEM (SDStep a (sie_fresh qs)) qs
Proof
  strip_tac >>
  `MEM (sie_fresh qs) (MAP sie_index qs)` by
    (simp[MEM_MAP] >> metis_tac[sie_index_def]) >>
  drule MAX_LIST_PROPERTY >> simp[sie_fresh_def]
QED

Theorem sie_tables_valid:
  svw_wf (sie_table a []) /\ svw_wf (sie_table a [(i,v)])
Proof simp[svw_wf_def,sie_table_def,sd_paths_def,sd_value_def]
QED

Theorem sie_only_one_step:
  sd_read (sie_table a []) q <> sd_read (sie_table a [(i,v)]) q <=> q = SDStep a i
Proof
  Cases_on `q` >>
  simp[sie_table_def,sd_read_def,sd_labels_def,sd_at_def,ALOOKUP_def] >>
  rw[] >> gvs[sd_value_def,sd_origin_def,sd_paths_def,ALOOKUP_def,sd_local_def]
QED

Theorem sie_finite_reads:
  (!q. MEM q qs ==> sd_read (sie_table a []) q =
          sd_read (sie_table a [(sie_fresh qs,v)]) q) /\
  sd_read (sie_table a []) (SDStep a (sie_fresh qs)) <>
    sd_read (sie_table a [(sie_fresh qs,v)]) (SDStep a (sie_fresh qs))
Proof metis_tac[sie_fresh_unasked,sie_only_one_step]
QED

(* Equality is required only on questions the left client actually called.
   It therefore applies when a later index is computed from an earlier reply. *)
Theorem sie_replay:
  (!q. MEM q (MAP FST (sdd_play fuel installed left choose past)) ==> left q = right q) ==>
    sdd_play fuel installed left choose past = sdd_play fuel installed right choose past
Proof
  strip_tac >> CCONTR_TAC >> drule sdd_used_separator >> strip_tac >>
  `MEM q (MAP FST (sdd_play fuel installed left choose past))`
     by (simp[MEM_MAP] >> metis_tac[FST]) >>
  fs[sdd_one_query] >> metis_tac[]
QED

(* Even with the complete point-query interface, a finite dialogue at the
   empty map has an indistinguishable single-entry extension. Both parents
   have the same one-element roster, reading, origin and public citation. *)
Theorem sie_adaptive_gap:
  let read = sdi_reply world root tag (sie_table a []);
      seen = MAP FST (sdd_play fuel (sdi_installed methods) read choose past);
      i = sie_fresh seen
  in ~MEM (SDStep a i) seen /\
     sdd_play fuel (sdi_installed methods) read choose past =
     sdd_play fuel (sdi_installed methods)
       (sdi_reply world root tag (sie_table a [(i,v)])) choose past /\
     sd_read (sie_table a []) (SDStep a i) <> sd_read (sie_table a [(i,v)]) (SDStep a i)
Proof
  simp[LET_THM,sie_fresh_unasked,sie_only_one_step] >>
  irule sie_replay >> rpt strip_tac >> simp[sdi_reply_def] >>
  metis_tac[sie_finite_reads]
QED

Theorem sie_no_finite_export:
  (!i. export (sie_table a []) <> export (sie_table a [(i,v)])) ==>
  ~(!rows. svw_wf rows ==>
       finish (sdd_play fuel (sdi_installed methods) (sdi_reply world root tag rows)
                        choose past) = export rows)
Proof
  strip_tac >> strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM] sie_adaptive_gap) >>
  strip_tac >>
  metis_tac[sie_tables_valid]
QED

(* This special case asks for a single Boolean, even though a complete
   sparse-map export supplies every present index and its label. *)
Theorem sie_no_finite_empty_test:
  ~(!rows. svw_wf rows ==>
       finish (sdd_play fuel (sdi_installed methods) (sdi_reply world root tag rows)
                        choose past) = NULL (sd_paths (sd_at rows a)))
Proof
  mp_tac (BETA_RULE (Q.INST [`export` |-> `λrows. NULL (sd_paths (sd_at rows a))`]
                   (INST_TYPE [alpha |-> bool] sie_no_finite_export))) >>
  simp[sie_table_def,sd_at_def,ALOOKUP_def,sd_paths_def]
QED

Theorem sie_release_difference:
  sic_can_seal portable methods ==>
  (sic_release methods (sie_table a []) <> sic_release methods (sie_table a [(i,v)]) <=>
   MEM 4 methods)
Proof
  strip_tac >>
  `(sic_release methods (sie_table a []) = sic_release methods (sie_table a [(i,v)])) <=>
    !q. sdi_installed methods q ==>
        sd_read (sie_table a []) q = sd_read (sie_table a [(i,v)]) q`
    by metis_tac[sic_export_exact,sie_tables_valid] >>
  asm_rewrite_tac[] >> simp[sie_only_one_step,sdi_installed_def,sdi_method_def]
QED

(* The seal and its step permission make the difference observable as a
   finite export. No finite point-query computation produces that export on
   every well-formed source, even with unlimited computation on the replies. *)
Theorem sie_no_finite_release:
  sic_can_seal portable methods /\ MEM 4 methods ==>
  ~(!rows. svw_wf rows ==>
     finish (sdd_play fuel (sdi_installed methods) (sdi_reply world root tag rows)
                      choose past) = sic_release methods rows)
Proof
  strip_tac >>
  mp_tac (Q.INST [`export` |-> `sic_release methods`,`a` |-> `0`,`v` |-> `0`]
            (INST_TYPE [alpha |-> ``:(num # sd_row) list``] sie_no_finite_export)) >>
  metis_tac[sie_release_difference]
QED

(* The bound comes from this client's actual stop on one blank parent.
   Other parents may take arbitrarily longer. Once the same finite journal
   is replayed on the extension, the client makes the same stop decision. *)
Theorem sie_no_total_release:
  let run = λrows fuel. sdd_play fuel (sdi_installed methods)
                           (sdi_reply world root tag rows) choose past in
  sic_can_seal portable methods /\ MEM 4 methods /\
  (?fuel. choose (past ++ run (sie_table a []) fuel) = NONE) ==>
  ~(!rows fuel. svw_wf rows /\ choose (past ++ run rows fuel) = NONE ==>
                finish (run rows fuel) = sic_release methods rows)
Proof
  pure_rewrite_tac [LET_THM] >> BETA_TAC >> strip_tac >> strip_tac >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM] (Q.INST [`v` |-> `0`] sie_adaptive_gap)) >>
  strip_tac >>
  `!i. sic_release methods (sie_table a []) <> sic_release methods (sie_table a [(i,0)])`
    by metis_tac[sie_release_difference] >>
  metis_tac[sie_tables_valid]
QED
