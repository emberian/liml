Theory fieldRegraftWords
Ancestors fieldRegraftArchive replyProtocolService residentChartTermWords
          calculusPacketCanonical calculusWire natFrames list pair option

(* The old archive has an explicit word length. The second archive
   occupies the entire suffix, so the caller cannot append another field
   or program at the receiving end. Each fact count counts triples. *)
Definition frg_blocks_def:
  frg_blocks hist facts prog oldWords newWords =
    let source = dc_pack_term prog in
    LENGTH hist :: LENGTH facts :: LENGTH source :: LENGTH oldWords ::
      (rc_write_facts hist ++ rc_write_facts facts ++ source ++ oldWords ++ newWords)
End

Definition frg_packet_def:
  frg_packet hist facts prog a past p flight b q target =
    frg_blocks hist facts prog (rp_archive a past p flight) (rp_archive b [] q target)
End

Definition frg_read_blocks_def:
  frg_read_blocks (nh::nc::nt::na::ws) =
    (case rc_read_facts nh ws of NONE => NONE | SOME (hist,r0) =>
     case rc_read_facts nc r0 of NONE => NONE | SOME (facts,r1) =>
     case take_fields nt r1 of NONE => NONE | SOME (source,r2) =>
     case dc_parse_term source of NONE => NONE | SOME prog =>
     case take_fields na r2 of NONE => NONE | SOME (oldWords,newWords) =>
       SOME (hist,facts,prog,oldWords,newWords)) /\
  frg_read_blocks _ = NONE
End

Definition frg_parse_def:
  frg_parse ws =
    case frg_read_blocks ws of NONE => NONE | SOME (hist,facts,prog,oldWords,newWords) =>
    case frg_read_archive oldWords of NONE => NONE | SOME (a,past,p,flight) =>
    case frg_read_archive newWords of
      SOME (b,[],q,target) => SOME (hist,facts,prog,a,past,p,flight,b,q,target)
    | _ => NONE
End

Definition frg_wire_with_def:
  frg_wire_with serve ws =
    case frg_parse ws of NONE => [2n] | SOME (hist,facts,prog,a,past,p,flight,b,q,target) =>
      serve hist facts prog a past p flight b q target
End

Triviality frg_fields_exact:
  take_fields n ws = SOME (xs,rest) <=> n = LENGTH xs /\ ws = xs ++ rest
Proof metis_tac[take_fields_sound,take_fields_append]
QED

Theorem frg_read_blocks_exact:
  frg_read_blocks ws = SOME (hist,facts,prog,oldWords,newWords) <=>
  ws = frg_blocks hist facts prog oldWords newWords
Proof
  Cases_on `ws` >- simp[frg_read_blocks_def,frg_blocks_def,LET_THM] >>
  Cases_on `t` >- simp[frg_read_blocks_def,frg_blocks_def,LET_THM] >>
  Cases_on `t'` >- simp[frg_read_blocks_def,frg_blocks_def,LET_THM] >>
  Cases_on `t` >- simp[frg_read_blocks_def,frg_blocks_def,LET_THM] >>
  simp[frg_read_blocks_def,frg_blocks_def,LET_THM,AllCaseEqs(),
       frg_fields_exact,rc_read_facts_exact,dc_parse_term_exact] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem frg_blocks_roundtrip[simp]:
  frg_read_blocks (frg_blocks hist facts prog oldWords newWords) =
    SOME (hist,facts,prog,oldWords,newWords)
Proof simp[frg_read_blocks_exact]
QED

Theorem frg_parse_exact:
  frg_parse ws = SOME (hist,facts,prog,a,past,p,flight,b,q,target) <=>
  frg_issued flight /\ frg_issued target /\
  ws = frg_packet hist facts prog a past p flight b q target
Proof
  simp[frg_parse_def,frg_packet_def,AllCaseEqs(),frg_read_blocks_exact,
       frg_read_archive_exact] >> metis_tac[]
QED

Theorem frg_packet_roundtrip[simp]:
  frg_issued flight /\ frg_issued target ==>
  frg_parse (frg_packet hist facts prog a past p flight b q target) =
    SOME (hist,facts,prog,a,past,p,flight,b,q,target)
Proof simp[frg_parse_exact]
QED

Theorem frg_wire_packet:
  frg_issued flight /\ frg_issued target ==>
  frg_wire_with serve (frg_packet hist facts prog a past p flight b q target) =
    serve hist facts prog a past p flight b q target
Proof simp[frg_wire_with_def]
QED

Theorem frg_reject_preloaded_target:
  frg_issued target ==>
  frg_wire_with serve (frg_blocks hist facts prog oldWords
    (rp_archive b (field::prior) q target)) = [2]
Proof
  strip_tac >>
  simp[frg_wire_with_def,frg_parse_def,frg_read_blocks_exact,
       frg_read_archive_roundtrip] >>
  Cases_on `frg_read_archive oldWords` >> simp[] >>
  PairCases_on `x` >> simp[]
QED

(* Successful parsing leaves neither an unidentified program suffix nor
   a previously supplied destination field. Both original flights have
   separately passed the operation-29 archive decoder. *)
Theorem frg_wire_exact:
  out <> [2] ==>
  (frg_wire_with serve ws = out <=>
   ?hist facts prog a past p flight b q target.
     frg_issued flight /\ frg_issued target /\
     ws = frg_packet hist facts prog a past p flight b q target /\
     serve hist facts prog a past p flight b q target = out)
Proof
  strip_tac >> reverse eq_tac >- (rpt strip_tac >> gvs[frg_wire_packet]) >>
  Cases_on `frg_parse ws` >- simp[frg_wire_with_def] >>
  PairCases_on `x` >> simp[frg_wire_with_def] >>
  fs[frg_parse_exact] >> metis_tac[]
QED
