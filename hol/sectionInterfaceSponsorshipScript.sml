Theory sectionInterfaceSponsorship
Ancestors sectionInterfaceRelease sectionViewWire list rich_list pair option arithmetic

(* The donor's order is the wire order. The sponsor supplies a ceiling and
   a local portability flag. A sponsor may install a view with no methods. *)
Definition sis_meet_def:
  sis_meet (donor:num list) ceiling = FILTER (λm. MEM m ceiling) donor
End

Definition sis_install_def:
  sis_install methods image (ceiling,portable) =
    let allowed = sis_meet methods ceiling in
    (allowed,portable,sic_release allowed image)
End

Definition sis_hop_def:
  sis_hop portable methods rows sponsor =
    if sic_can_seal portable methods then
      SOME (sis_install methods (sic_release methods rows) sponsor)
    else NONE
End

Definition sis_chain_def:
  sis_chain portable methods rows [] = SOME (methods,portable,rows) /\
  sis_chain portable methods rows (sponsor::rest) =
    case sis_hop portable methods rows sponsor of NONE => NONE
    | SOME (allowed,flag,image) => sis_chain flag allowed image rest
End

Definition sis_methods_def:
  sis_methods methods (sponsors:(num list # bool) list) =
    FILTER (λm. EVERY (λs. MEM m (FST s)) sponsors) methods
End

Theorem sis_method_survives:
  MEM m (sis_methods methods sponsors) <=>
    MEM m methods /\ !s. MEM s sponsors ==> MEM m (FST s)
Proof simp[sis_methods_def,MEM_FILTER,EVERY_MEM] >> metis_tac[]
QED

Theorem sis_methods_nil[simp]:
  sis_methods methods [] = methods
Proof simp[sis_methods_def,FILTER_EQ_ID,EVERY_MEM]
QED

Theorem sis_methods_cons:
  sis_methods methods ((ceiling,flag)::rest) = sis_methods (sis_meet methods ceiling) rest
Proof
  Induct_on `methods` >> simp[sis_methods_def,sis_meet_def] >>
  gen_tac >> Cases_on `MEM h ceiling` >> Cases_on `EVERY (λs. MEM h (FST s)) rest` >>
  gvs[sis_methods_def,sis_meet_def]
QED

Triviality sis_release_subset:
  svw_wf rows /\ (!m. MEM m next ==> MEM m prior) ==>
    sic_release next (sic_release prior rows) = sic_release next rows
Proof
  strip_tac >> simp[sic_release_inter] >> irule sic_release_ext >> simp[MEM_FILTER] >>
  metis_tac[]
QED

Theorem sis_hop_exact:
  svw_wf rows ==>
    sis_hop portable methods rows (ceiling,flag) =
    if sic_can_seal portable methods then
      SOME (sis_meet methods ceiling,flag,sic_release (sis_meet methods ceiling) rows)
    else NONE
Proof
  simp[sis_hop_def,sis_install_def] >> rw[] >>
  `!m. MEM m (sis_meet methods ceiling) ==> MEM m methods` by simp[sis_meet_def,MEM_FILTER] >>
  metis_tac[sis_release_subset]
QED

Triviality sis_seal_meet:
  sic_can_seal portable methods ==>
  (sic_can_seal flag (sis_meet methods ceiling) <=> sic_can_seal flag ceiling)
Proof simp[sic_can_seal_def,sis_meet_def,MEM_FILTER] >> metis_tac[]
QED

(* Every earlier custodian must be able to reseal. The last recipient can
   accept a nonportable or roster-free view for its own local use. *)
Theorem sis_chain_exact:
  !prior portable methods rows last.
  svw_wf rows ==>
  sis_chain portable methods rows (prior ++ [last]) =
    if sic_can_seal portable methods /\
       EVERY (λs. sic_can_seal (SND s) (FST s)) prior
    then SOME (sis_methods methods (prior ++ [last]), SND last,
               sic_release (sis_methods methods (prior ++ [last])) rows)
    else NONE
Proof
  Induct
  >- (rpt gen_tac >> PairCases_on `last` >>
      simp[sis_methods_cons,sis_chain_def,sis_hop_exact] >> rw[]) >>
  rpt gen_tac >> PairCases_on `h` >> strip_tac >>
  simp[sis_chain_def,sis_hop_exact,sis_methods_cons] >>
  Cases_on `sic_can_seal portable methods` >> simp[] >>
  `sic_can_seal h1 (sis_meet methods h0) <=> sic_can_seal h1 h0` by metis_tac[sis_seal_meet] >>
  simp[sic_release_wf] >> rw[] >> CONV_TAC SYM_CONV >> irule sis_release_subset >> simp[sis_method_survives] >> metis_tac[]
QED

Theorem sis_chain_no_escalation:
  !sponsors portable methods rows allowed flag image.
  sis_chain portable methods rows sponsors = SOME (allowed,flag,image) ==>
  (MEM m allowed <=> MEM m methods /\ !s. MEM s sponsors ==> MEM m (FST s))
Proof
  Induct >> simp[sis_chain_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[sis_hop_def,sis_install_def] >> rw[] >> gvs[] >>
  qpat_x_assum `!p ms r al fl im. _` (fn th => drule th) >>
  simp[sis_meet_def,MEM_FILTER,FORALL_PROD] >> metis_tac[]
QED

(* Portability admits whole-image enumeration of granted sparse indices.
   A point lookup grant, including the step method, cannot grant that right. *)
Theorem sis_onward_exact:
  !sponsors portable methods rows.
  svw_wf rows ==>
  ((?allowed flag image.
      sis_chain portable methods rows sponsors = SOME (allowed,flag,image) /\
      sic_can_seal flag allowed) <=>
   sic_can_seal portable methods /\ EVERY (λs. sic_can_seal (SND s) (FST s)) sponsors)
Proof
  Induct >> simp[sis_chain_def] >> rpt gen_tac >> PairCases_on `h` >> strip_tac >>
  simp[sis_hop_exact] >> Cases_on `sic_can_seal portable methods` >> simp[] >>
  `sic_can_seal h1 (sis_meet methods h0) <=> sic_can_seal h1 h0` by metis_tac[sis_seal_meet] >>
  simp[sic_release_wf]
QED

Theorem sis_prefix_intersection:
  !prior methods. sis_methods methods (prior ++ later) =
                  sis_methods (sis_methods methods prior) later
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >> simp[sis_methods_cons]
QED

Theorem sis_local_only:
  sic_can_seal portable methods /\ ~sic_can_seal flag ceiling ==>
    (?image. sis_hop portable methods rows (ceiling,flag) =
             SOME (sis_meet methods ceiling,flag,image)) /\
    (!next. sis_chain portable methods rows [(ceiling,flag);next] = NONE)
Proof
  simp[sis_hop_def,sis_install_def,sis_chain_def] >> strip_tac >>
  `~sic_can_seal flag (sis_meet methods ceiling)` by metis_tac[sis_seal_meet] >>
  simp[]
QED
