Theory sectionViewInstall
Ancestors sectionDisclosureGrant sectionDisclosure sectionDisclosureBit list
          rich_list alist option pair arithmetic

(* A support entry is (truth word, receipt selector, archived route length).
   Route coordinates and unbounded length-sized witness lists never enter
   the private packet. A hop grant is (selector, offset, public index, alias). *)
Definition svi_lengths_def:
  svi_lengths (rows:(num # num # num) list) = MAP (λ(bit,tok,len). (tok,len)) rows
End
Definition svi_class_def:
  svi_class selected (rows:(num # num # num) list) =
    if selected then SOME (MAP (λ(bit,tok,len). (bit = 1,tok)) rows) else NONE
End
Definition svi_consistent_def:
  svi_consistent (lens:(num # num) list) <=>
    EVERY (λ(t,n). ALOOKUP lens t = SOME n) lens
End
Definition svi_valid_def:
  svi_valid rows (hops:(num # num # num # num) list) <=>
    EVERY (λ(bit,tok,len). bit < 2) rows /\ svi_consistent (svi_lengths rows) /\
    ALL_DISTINCT (MAP (λ(tok,off,idx,label). idx) hops)
End
Definition svi_path_def:
  svi_path (lens:(num # num) list) (tok,off,idx:num,label:num) =
    (case ALOOKUP lens tok of NONE => NONE
     | SOME n => if off < n then SOME (idx,label) else NONE)
End
Definition svi_project_def:
  svi_project name reading selected rows origin hops =
    let supports = svi_class selected rows;
        lens = if selected then svi_lengths rows else []
    in (name:num, SDRow (sdc_bit reading supports) (sdc_handle supports origin)
                        (mapPartial (svi_path lens) hops))
End

(* Repeated payments with the same selector are fine exactly while their
   route lengths are functional. Neither multiplicity nor payment order is
   needed to specify the archived route length of a particular selector. *)
Theorem svi_consistent_exact:
  svi_consistent lens <=>
    !t a b. MEM (t,a) lens /\ MEM (t,b) lens ==> a = b
Proof
  simp[svi_consistent_def,EVERY_MEM,FORALL_PROD] >> eq_tac >> rpt strip_tac
  >- metis_tac[SOME_11] >>
  Cases_on `ALOOKUP lens p_1` >> gvs[] >>
  metis_tac[ALOOKUP_NONE,MEM_MAP,FST,ALOOKUP_MEM]
QED

Theorem svi_token_member:
  sdc_holds (svi_class selected rows) tok <=>
  selected /\ MEM tok (MAP FST (svi_lengths rows))
Proof
  Cases_on `selected` >> simp[sdc_holds_def,svi_class_def,svi_lengths_def,
                              MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Definition svi_grant_hop_def:
  svi_grant_hop (tok:num,off,idx,label) = SDGrantHop tok off idx label
End

(* This is the producer's obligation at the cut. Only route lengths for
   tokens actually carried by the class constrain the private dictionary. *)
Definition svi_archive_def:
  svi_archive rows paths <=>
    !t n. MEM (t,n) (svi_lengths rows) ==> OPTION_MAP LENGTH (paths t) = SOME n
End

Theorem svi_archive_consistent:
  svi_archive rows paths ==> svi_consistent (svi_lengths rows)
Proof simp[svi_archive_def,svi_consistent_exact] >> metis_tac[SOME_11]
QED

Theorem svi_path_exact:
  svi_archive rows paths ==>
  svi_path (if selected then svi_lengths rows else []) (tok,off,idx,label) =
  sdc_path (svi_class selected rows) paths (SDGrantHop tok off idx label)
Proof
  Cases_on `selected` >> simp[svi_path_def,sdc_path_def,sdc_openable_def,svi_token_member] >>
  Cases_on `ALOOKUP (svi_lengths rows) tok` >> simp[] >>
  strip_tac
  >- (fs[ALOOKUP_NONE] >> simp[]) >>
  imp_res_tac ALOOKUP_MEM >>
  `MEM tok (MAP FST (svi_lengths rows))` by (simp[MEM_MAP,EXISTS_PROD] >> metis_tac[]) >>
  fs[svi_archive_def] >> Cases_on `paths tok` >> simp[] >> metis_tac[OPTION_MAP_DEF,SOME_11,NOT_SOME_NONE]
QED

Theorem svi_paths_exact:
  !hops. svi_archive rows paths ==>
    mapPartial (svi_path (if selected then svi_lengths rows else [])) hops =
    mapPartial (sdc_path (svi_class selected rows) paths) (MAP svi_grant_hop hops)
Proof
  Induct >- simp[] >> gen_tac >> PairCases_on `h` >> strip_tac >>
  `svi_path (if selected then svi_lengths rows else []) (h0,h1,h2,h3) =
   sdc_path (svi_class selected rows) paths (SDGrantHop h0 h1 h2 h3)` by metis_tac[svi_path_exact] >>
  simp[svi_grant_hop_def]
QED

Theorem svi_project_emit:
  classes point = svi_class selected rows /\ svi_archive rows paths ==>
  svi_project name reading selected rows origin hops =
    sdc_emit classes paths (SDGrant name point reading origin (MAP svi_grant_hop hops))
Proof simp[svi_project_def,sdc_emit_def,LET_THM,svi_paths_exact]
QED
