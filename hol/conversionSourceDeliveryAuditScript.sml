Theory conversionSourceDeliveryAudit
Ancestors
  conversionSourceReplay conversionScriptMachine conversionSourceCode
  conversionSource list pair option sum

(* Once a receipt has reconstructed an outstanding instruction, all subsequent
   events may be audited starting there, with its reconstructed frame history. *)
Theorem csa_append:
  !rd admit code hs t. !rest mid u.
    csa_validate rd admit code hs t = SOME (rest,mid) ==>
    csa_validate rd admit code hs (t ++ u) = csa_validate rd admit rest mid u
Proof
  recInduct csa_validate_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `tape` >> simp[csa_validate_def] >> rw[] >> gvs[csa_validate_def])
  >- simp[csa_validate_def]
  >- (strip_tac >> Cases_on `cs_at ph hs`
      >- (Cases_on `tape` >> simp[csa_validate_def] >> rw[] >> gvs[csa_validate_def])
      >> simp[csa_validate_def])
  >> strip_tac >> Cases_on `tape` >> simp[csa_validate_def]
  >> PairCases_on `h` >> simp[] >> rpt gen_tac >> strip_tac >>
     fs[AllCaseEqs()] >> gvs[] >> metis_tac[]
QED

(* Historical facts may be custodian-specific. A joint verifier can accept
   either issuing cut's response while the selected guard path and resulting
   PC remain fixed by the actual journal. *)
Theorem csa_two_custodians:
  csa_validate rd first code hs t = SOME (mid,hs1) /\
  csa_validate rd second mid hs1 u = SOME (rest,hs2) ==>
  csa_validate rd (λlive origin op out. first live origin op out \/ second live origin op out)
               code hs (t ++ u) = SOME (rest,hs2)
Proof
  strip_tac >>
  qabbrev_tac `both = λlive origin op out. first live origin op out \/ second live origin op out` >>
  `csa_validate rd both code hs t = SOME (mid,hs1)` by
    (irule csa_validate_weaken >> qexists_tac `first` >> simp[Abbr`both`]) >>
  `csa_validate rd both mid hs1 u = SOME (rest,hs2)` by
    (irule csa_validate_weaken >> qexists_tac `second` >> simp[Abbr`both`]) >>
  metis_tac[csa_append]
QED

(* The two workers can use different admission functions. Only the replayable
   fields of the handoff state have to agree; the receiver chooses its fuel. *)
Theorem csa_two_drives:
  csw_drive rd act1 code seed = (why1,middle,mid) /\
  handoff.cs_history = middle.cs_history /\ handoff.cs_path = middle.cs_path /\
  csw_drive rd act2 mid handoff = (why2,final,rest) ==>
  ?t u. middle.cs_path = REVERSE t ++ seed.cs_path /\
        final.cs_path = REVERSE u ++ middle.cs_path /\
        csa_validate rd (λlive origin op out. act1 live origin op = INR out)
          code seed.cs_history t = SOME (mid,middle.cs_history) /\
        csa_validate rd (λlive origin op out. act2 live origin op = INR out)
          mid middle.cs_history u = SOME (rest,final.cs_history) /\
        final.cs_path = REVERSE (t ++ u) ++ seed.cs_path /\
        csa_validate rd (λlive origin op out. act1 live origin op = INR out \/
                                               act2 live origin op = INR out)
          code seed.cs_history (t ++ u) = SOME (rest,final.cs_history)
Proof
  strip_tac >>
  qpat_x_assum `csw_drive rd act1 code seed = _`
    (qx_choose_then `t` strip_assume_tac o MATCH_MP csa_recover_events) >>
  qpat_x_assum `csw_drive rd act2 mid handoff = _`
    (qx_choose_then `u` strip_assume_tac o MATCH_MP csa_recover_events) >>
  qpat_assum `handoff.cs_history = middle.cs_history`
    (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq])) >>
  qpat_assum `csa_validate _ _ code _ t = _` (fn one =>
    qpat_assum `csa_validate _ _ mid _ u = _` (fn two =>
      assume_tac (BETA_RULE (MATCH_MP csa_two_custodians (CONJ one two))))) >>
  qexistsl_tac [`t`,`u`] >> gvs[REVERSE_APPEND,APPEND_ASSOC]
QED

Theorem csa_refilled_drive_audit:
  csw_drive rd act1 code seed = (why1,middle,mid) /\
  csw_drive rd act2 mid (middle with cs_fuel := fuel) = (why2,final,rest) ==>
  csa_validate rd (λlive origin op out. act1 live origin op = INR out \/
                                        act2 live origin op = INR out)
    code seed.cs_history
    (REVERSE (TAKE (LENGTH final.cs_path - LENGTH seed.cs_path) final.cs_path))
    = SOME (rest,final.cs_history)
Proof
  strip_tac >>
  drule_then (drule_then strip_assume_tac) (SIMP_RULE (srw_ss()) []
    (Q.INST [`handoff` |-> `middle with cs_fuel := fuel`] csa_two_drives)
    |> REWRITE_RULE [GSYM AND_IMP_INTRO]) >>
  `REVERSE (TAKE (LENGTH final.cs_path - LENGTH seed.cs_path) final.cs_path) = t ++ u`
    by simp[TAKE_APPEND1,TAKE_LENGTH_ID_rwt] >>
  simp[]
QED
