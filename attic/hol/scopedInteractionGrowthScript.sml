Theory scopedInteractionGrowth
Ancestors scopedInteractionGate scopedDebtCredit scopedDebtAdmission scopedReplyFamily
          scopedFamilyGrowth list alist option pair

(* Adoption starts the target at the recipient's standing cut. A paid old
   site may reappear after its edition-local payment expires. Evaluation of
   the new cases happens against the same suspended row and whole journal. *)
Theorem sigg_adopt_reached:
  let old = SFEdition A v cs; grew = SFEdition A u (cs ++ extra) in
  sf_gate archived old q row j = SFWait slots debt /\ sf_extends old grew ==>
  sde_report standing payments old (SOME grew) q row j =
    case sf_require (row::j) extra of
       NONE => SFUnavailable
     | SOME fresh => sdp_view (slots ++ fresh) standing
Proof
  simp_tac bool_ss[LET_THM] >> strip_tac >>
  gvs[sf_gate_def,sf_extends_def,AllCaseEqs()] >>
  Cases_on `sf_require (row::j) extra` >>
  simp[sde_report_def,sf_gate_def,sf_require_append,sf_extends_def,sdp_view_def] >>
  gvs[EXISTS_MEM,EVERY_MEM] >> metis_tac[]
QED

Triviality sigg_lookup_ground:
  ALOOKUP slots id = SOME g ==> MEM g (MAP SND slots)
Proof
  strip_tac >> imp_res_tac ALOOKUP_MEM >>
  simp[MEM_MAP] >> metis_tac[pairTheory.SND]
QED

(* The old label always addresses its original triple in a successful
   extension. Retaining a clickable request has an exact extra condition:
   that triple must be unpaid under the receiving edition's current cut. *)
Theorem sigg_request_survives:
  let old = SFEdition A v cs; grew = SFEdition A u (cs ++ extra) in
  sf_gate archived old q row j = SFWait slots debt /\ sf_extends old grew /\
  ALOOKUP slots id = SOME g /\ sf_require (row::j) extra = SOME fresh ==>
    (sig_select grew (sde_report standing payments old (SOME grew) q row j)
                catalog (SIGRequest id) =
     if MEM g standing then NONE else SOME (SIGAsk id g))
Proof
  simp_tac bool_ss[LET_THM] >> strip_tac >>
  `sde_report standing payments (SFEdition A v cs) (SOME (SFEdition A u (cs ++ extra))) q row j =
     sdp_view (slots ++ fresh) standing` by
    (mp_tac (SIMP_RULE bool_ss [LET_THM] sigg_adopt_reached) >> simp[]) >>
  imp_res_tac sigg_lookup_ground >>
  Cases_on `MEM g standing`
  >- (Cases_on `sf_holes standing (slots ++ fresh) = []` >>
      simp[sdp_view_def,sig_select_def,ALOOKUP_APPEND,sf_holes_mem]) >>
  `MEM g (sf_holes standing (slots ++ fresh))` by simp[sf_holes_mem] >>
  `sf_holes standing (slots ++ fresh) <> []` by metis_tac[MEM] >>
  simp[sdp_view_def,sig_select_def,ALOOKUP_APPEND]
QED

Theorem sigg_fresh_debt_order:
  sf_holes standing (slots ++ fresh) =
  sf_holes standing slots ++ sf_holes (sf_holes standing slots ++ standing) fresh
Proof simp[sfg_holes_append]
QED
