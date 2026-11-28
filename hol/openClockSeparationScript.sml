Theory openClockSeparation
Ancestors
  openClockImage openClockView openImage requestTransport list alist option pair arithmetic

(* A single well-formed resident can separate missing evidence, a changed
   reply, and a changed mark at its chosen key by its terminal outcome. *)
Definition ocs_probe_def:
  ocs_probe q = [OIAsk q [] 1; OIStop 0 2 1]
End

Definition ocs_measure_def:
  ocs_measure q NONE = OIParked 0 q /\
  ocs_measure q (SOME (a,b)) = OIValue 1 (2 * a + 2 + if b then 1 else 0)
End

Theorem ocs_probe_ok[simp]:
  oi_image_ok (ocs_probe q) 0
Proof simp[ocs_probe_def,oi_image_ok_def,oi_node_ok_def]
QED

val ocs_drive_one = (oi_drive_def |> CONJUNCT2 |> SPEC_ALL |> Q.INST [`n` |-> `0`]
                                  |> REWRITE_RULE [GSYM ONE])
val ocs_fetch_one = (oi_fetch_def |> CONJUNCT2 |> CONJUNCT2 |> SPEC_ALL |> Q.INST [`i` |-> `0`]
                                  |> REWRITE_RULE [GSYM ONE])

Theorem ocs_probe_out:
  FST (oc_image_run vs (ocs_probe q) (ocs_probe q) 0 [] raw [] 1) =
    ocs_measure q (oc_cut vs (ALOOKUP raw) q)
Proof
  simp[oc_image_run_def,oi_run_def,oc_facts_distinct,oi_load_def] >>
  Cases_on `oc_cut vs (ALOOKUP raw) q` >> simp[ocs_probe_def,ocs_drive_one,ocs_fetch_one,oi_drive_def,
    oi_step_def,oi_fetch_def,oc_facts_lookup,oc_asks_def,ocs_measure_def,oi_next_def] >>
  PairCases_on `x` >> Cases_on `x1` >>
  simp[ocs_measure_def,ocs_fetch_one,oi_drive_def,oi_step_def,oi_fetch_def,oi_next_def,
       oi_eval_def,oi_clock_def,oi_last_def,rq_clock_code_def,rq_bit_def]
QED

Theorem ocs_measure_inj:
  !s t. ocs_measure q s = ocs_measure q t <=> s = t
Proof
  Cases >> Cases >> simp[ocs_measure_def] >> PairCases_on `x` >> simp[ocs_measure_def] >>
  PairCases_on `x'` >> Cases_on `x1` >> Cases_on `x'1` >> simp[ocs_measure_def] >> strip_tac >> pop_assum (mp_tac o AP_TERM ``EVEN``) >> simp[EVEN_ADD,EVEN_MULT]
QED

Theorem ocs_resident_locality:
  (!q. MEM q (oc_scope tape new) ==>
      oc_cut vs (ALOOKUP raw) q = oc_cut ws (ALOOKUP other) q) ==>
  oc_image_run vs old new entry tape raw grants fuel =
    oc_image_run ws old new entry tape other grants fuel
Proof
  strip_tac >>
  `oc_facts vs tape new raw = oc_facts ws tape new other`
    by (simp[oc_facts_def] >> irule oc_record_ext >> simp[]) >>
  simp[oc_image_run_def]
QED

(* Contextual equivalence at a cut over the entire first-order executable
   language. Only the terminal outcome (parked, value, write, etc.) is
   observed; the proof of reflection does not inspect the archived tape. *)
Theorem ocs_contextual_equivalence:
  (!old new entry tape grants fuel.
    oi_image_ok old entry /\ oi_image_ok new entry ==>
    FST (oc_image_run vs old new entry tape raw grants fuel) =
    FST (oc_image_run ws old new entry tape other grants fuel)) <=>
  oc_cut vs (ALOOKUP raw) = oc_cut ws (ALOOKUP other)
Proof
  eq_tac
  >- (strip_tac >> rw[FUN_EQ_THM] >>
      first_x_assum (qspecl_then [`ocs_probe x`,`ocs_probe x`,`0`,`[]`,`[]`,`1`] mp_tac) >>
      simp[ocs_probe_out,ocs_measure_inj])
  >> strip_tac >> rpt strip_tac >>
  AP_TERM_TAC >> irule ocs_resident_locality >> simp[]
QED
