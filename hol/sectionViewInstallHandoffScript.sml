Theory sectionViewInstallHandoff
Ancestors sectionViewInstallWire sectionViewInstall sectionViewWire sectionDisclosure
          sectionDisclosureGrant sectionDisclosureBit interactionResidentParts
          list pair option arithmetic

Triviality svih_reading_bound:
  sdc_bit read supports < 5
Proof
  Cases_on `supports` >> Cases_on `read` >>
  simp[sdc_bit_def,sdb_reading_def,sdb_signs_exact] >> rw[]
QED

(* Each admitted route retains the public index of that very declaration. *)
Triviality svih_indices:
  !hs. (ALL_DISTINCT (MAP (λ(t,o',i,l). i) hs) ==>
        ALL_DISTINCT (MAP FST (mapPartial (svi_path lens) hs))) /\
       (!i. MEM i (MAP FST (mapPartial (svi_path lens) hs)) ==>
            MEM i (MAP (λ(t,o',i,l). i) hs))
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >>
  Cases_on `ALOOKUP lens h0` >> simp[svi_path_def] >>
  Cases_on `h1 < x` >> simp[] >> metis_tac[]
QED

Theorem svih_project_wf:
  svi_valid rows hops ==> svw_wf [svi_project name reading selected rows origin hops]
Proof
  simp[svi_valid_def,svw_wf_def,svi_project_def,LET_THM,sd_value_def,sd_paths_def,
       svih_reading_bound] >> metis_tac[svih_indices]
QED

Theorem svih_reply_packet:
  1::(svi_reply pr ++ svw_put_query q) = svw_packet [pr] q
Proof
  Cases_on `pr` >>
  simp[svi_reply_def,svw_packet_def,svw_put_rows_def,iwr_list_def,iwr_pair_def,iwr_word_def]
QED

(* The second call consumes exactly the first call's returned row words. *)
Theorem svih_query_installed:
  svi_valid rows hops /\ (selected \/ rows = []) ==>
  svw_service (1::(svi_service (svi_packet name reading selected rows origin hops) ++
                    svw_put_query q)) =
  svw_answer (sd_read [svi_project name reading selected rows origin hops] q)
Proof
  disch_tac >>
  `svi_service (svi_packet name reading selected rows origin hops) =
   svi_reply (svi_project name reading selected rows origin hops)` by (irule svi_execute >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[svih_reply_packet] >> irule svw_execute >> irule svih_project_wf >>
  metis_tac[]
QED
