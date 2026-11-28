Theory fieldRegraftFusion
Ancestors
  fieldRegraftService fieldRegraftWords fieldRegraftFlight fieldRegraftComposition
  replyProtocolService replyProtocolCut dependentFrameDemand dependentFrame list pair option pred_set

Triviality frf_length_payload:
  (LENGTH xs :: (xs ++ u) = LENGTH ys :: (ys ++ v)) <=> xs = ys /\ u = v
Proof simp[] >> metis_tac[APPEND_11_LENGTH]
QED

(* A 40 packet can carry a completed return as well as a pending question.
   Only the latter admits the second regraft service's historical check. *)
Triviality frf_present_open:
  frg_path env p xs = SOME (flag,support) /\ rp_present G env fs a xs p f r = 8::words ==> flag
Proof
  Cases_on `rp_walk (p,env) xs` >- simp[frg_path_def] >> PairCases_on `x` >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  simp[frg_path_def,LET_THM,rp_present_def,rp_view_def] >> rw[] >>
  gvs[df_facts_report_def]
QED

Definition frf_funded_def:
  frf_funded cut flight answer code prefix G env anch receipt need <=>
    frg_flight flight answer = SOME (G,env,anch,receipt,need) /\ rp_check_code G code /\
    ?support. frg_path env code prefix = SOME (T,support) /\ set (need ++ support) SUBSET set cut
End

Theorem frf_open_handoff:
  frg_serve hist middle p a xs pa fa b pb fb = frg_success ys (8::words) ==>
  ?G av H bv anch ra rb an bn ds.
    frf_funded hist fa a pa xs G av anch ra an /\
    frf_funded middle fb b pb ys H bv anch rb bn /\
    frw_walk p 0 ra rb (pa,av) (pb,bv) xs = FRWMoved ys ds /\
    rp_wire (rp_packet middle [] (rp_archive b ys pb fb)) = 8::words
Proof
  simp[frg_success_def,frg_serve_success_iff,frf_length_payload] >> strip_tac >> gvs[] >>
  `flag` by metis_tac[frf_present_open] >> gvs[] >>
  qexistsl_tac [`G`,`env`,`H`,`ws`,`origin`,`r`,`s`,`need`,`more`,`ds`] >>
  simp[frf_funded_def,rp_packet_decodes] >> fs[] >> metis_tac[frg_resume_funded,APPEND_NIL]
QED

(* Factorization only needs to hold for the three recovered receipts with
   their common anchor. A flight which fails to recover or match still
   produces the same structural refusal on the direct and staged calls. *)
Definition frf_route_def:
  frf_route p q r fa a fb b fc c <=>
    !G av H bv I cv anch ra rb rc an bn cn.
      frg_flight fa a = SOME (G,av,anch,ra,an) /\
      frg_flight fb b = SOME (H,bv,anch,rb,bn) /\
      frg_flight fc c = SOME (I,cv,anch,rc,cn) ==>
        frc_factor p q r ra rb rc
End

(* The historical cuts may be chosen independently. Each must still fund
   the flight and consumed prefix of its own source checkpoint. *)
Theorem frf_funded_factor:
  frf_funded hist fa a pa xs G av anch ra an /\
  frf_funded middle fb b pb ys H bv anch rb bn /\
  frw_walk p 0 ra rb (pa,av) (pb,bv) xs = FRWMoved ys ds /\
  frf_route p q r fa a fb b fc c ==>
  !fs. frg_serve hist fs r a xs pa fa c pc fc = frg_serve middle fs q b ys pb fb c pc fc
Proof
  strip_tac >> gen_tac >>
  fs[frf_funded_def] >> simp[frg_serve_def,LET_THM,NULL_EQ,df_missing_empty] >>
  Cases_on `frg_flight fc c` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `anch = x2` >> simp[] >> gvs[frf_route_def] >>
  `frc_factor p q r ra rb x3` by metis_tac[] >>
  `frw_walk r 0 ra x3 (pa,av) (pc,x1) xs = frw_walk q 0 rb x3 (pb,bv) (pc,x1) ys`
    by metis_tac[frc_walk_factor] >> simp[frg_target_def]
QED

(* For every receiving cut, equality is equality of complete service
   replies, including mapped words, checkpoint, first failed field and all
   currently missing triples in their original order. *)
Theorem frf_serve_factor:
  frg_serve hist middle p a xs pa fa b pb fb = frg_success ys (8::words) /\
  frf_route p q r fa a fb b fc c ==>
  !fs. frg_serve hist fs r a xs pa fa c pc fc = frg_serve middle fs q b ys pb fb c pc fc
Proof
  strip_tac >> drule frf_open_handoff >> strip_tac >> metis_tac[frf_funded_factor]
QED

(* The second packet is built from the exact fields returned with the open
   intermediate checkpoint. The theorem covers every possible later cut. *)
Theorem frf_wire_then:
  frg_issued fa /\ frg_issued fb /\ frg_issued fc /\
  frc_uses frc_source p /\ frc_uses frc_destination q /\
  frg_wire (frg_packet hist middle p a xs pa fa b pb fb) = frg_success ys (8::words) ==>
  !fs. frg_wire (frg_packet hist fs (DCPThen p q) a xs pa fa c pc fc) =
       frg_wire (frg_packet middle fs q b ys pb fb c pc fc)
Proof
  rpt strip_tac >> fs[frg_wire_def,frg_wire_packet] >> irule frf_serve_factor >>
  qexistsl_tac [`p`,`words`] >> simp[frf_route_def,frc_then_factor] >> metis_tac[frg_wire_packet]
QED

(* Recover the exact C checkpoint and its cut-independent ordered demands
   from a successful second call. On another cut only the debt changes. *)
Theorem frf_destination_recut:
  frg_serve hist fs q b ys pb fb c pc fc = frg_success zs out ==>
  ?I cv anch rc cn flag support.
    frg_flight fc c = SOME (I,cv,anch,rc,cn) /\
    frg_path cv pc zs = SOME (flag,support) /\ set (cn ++ support) SUBSET set fs /\
    out = rp_wire (rp_packet fs [] (rp_archive c zs pc fc)) /\
    !later. frg_serve hist later q b ys pb fb c pc fc =
      if df_missing later (cn ++ support) = [] then
        frg_success zs (rp_wire (rp_packet later [] (rp_archive c zs pc fc)))
      else frg_debt 1 (df_missing later (cn ++ support))
Proof
  simp[Once frg_success_def,frg_serve_success_iff,frf_length_payload] >> strip_tac >> gvs[] >>
  conj_tac >- (simp[rp_packet_decodes] >> metis_tac[frg_resume_funded,APPEND_NIL]) >>
  simp[frg_serve_def,frg_target_def,LET_THM,NULL_EQ,df_missing_empty] >> rw[] >>
  fs[rp_packet_decodes,frg_success_def] >> metis_tac[frg_resume_funded,APPEND_NIL]
QED

Theorem frf_wire_checkpoint:
  frg_issued fa /\ frg_issued fb /\ frg_issued fc /\
  frc_uses frc_source p /\ frc_uses frc_destination q /\
  frg_wire (frg_packet hist middle p a xs pa fa b pb fb) = frg_success ys (8::words) /\
  frg_wire (frg_packet middle fs q b ys pb fb c pc fc) = frg_success zs out ==>
  ?I cv anch rc cn flag support.
    frg_flight fc c = SOME (I,cv,anch,rc,cn) /\
    frg_path cv pc zs = SOME (flag,support) /\ set (cn ++ support) SUBSET set fs /\
    out = rp_wire (rp_packet fs [] (rp_archive c zs pc fc)) /\
    !later. frg_wire (frg_packet hist later (DCPThen p q) a xs pa fa c pc fc) =
      if df_missing later (cn ++ support) = [] then
        frg_success zs (rp_wire (rp_packet later [] (rp_archive c zs pc fc)))
      else frg_debt 1 (df_missing later (cn ++ support))
Proof
  strip_tac >>
  `!later. frg_wire (frg_packet hist later (DCPThen p q) a xs pa fa c pc fc) =
           frg_wire (frg_packet middle later q b ys pb fb c pc fc)` by
    (gen_tac >> irule frf_wire_then >> metis_tac[]) >>
  simp[] >>
  `frg_serve middle fs q b ys pb fb c pc fc = frg_success zs out` by metis_tac[frg_wire_def,frg_wire_packet] >>
  drule frf_destination_recut >> simp[frg_wire_def,frg_wire_packet]
QED
