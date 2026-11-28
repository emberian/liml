Theory fieldRegraftArchive
Ancestors
  residentChartWire replyProtocolService replyProtocolWords dependentFrameWords
  natFrames list option pair arithmetic

(* Regrafting needs a selected branch. The ordinary issued-frame reader
   checks the reserved reply slot and six-word offer suffix. Mode zero
   operates on the plan and has no selected continuation to resume. *)
Definition frg_issued_def:
  frg_issued flight <=>
    case dc_read_issued flight of NONE => F |
      SOME (n,tape,m,i,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B) => m <> 0
End

Theorem frg_issued_exact:
  frg_issued flight <=>
  ?n tape m i old fresh ds ss vs s pre post l r w B.
    (m = 1 \/ m = 2) /\ LENGTH tape = n + 6 /\
    flight = df_frame n tape m i old fresh ds ss vs s pre post l r w 0 B
Proof
  `frg_issued flight <=>
   ?n tape m i old fresh ds ss vs s pre post l r w B.
     dc_read_issued flight = SOME (n,tape,m,i,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B) /\
     m <> 0` by
    (Cases_on `dc_read_issued flight` >> simp[frg_issued_def] >>
     PairCases_on `x` >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[dc_read_issued_exact] >>
  `!m:num. (m <= 2 /\ m <> 0 <=> m = 1 \/ m = 2)` by decide_tac >>
  metis_tac[]
QED

(* The protocol bytecode delimits itself and returns its unconsumed suffix.
   The suffix must itself be one complete issued frame, so the live caller
   cannot attach ignored trailing words after an archived continuation. *)
Definition frg_read_archive_def:
  frg_read_archive (answer::n::data) =
    (case take_fields n data of NONE => NONE | SOME (fields,code) =>
     case rp_parse code of NONE => NONE | SOME (p,flight) =>
       if frg_issued flight then SOME (answer,fields,p,flight) else NONE) /\
  frg_read_archive _ = NONE
End

Theorem frg_read_archive_exact:
  frg_read_archive ws = SOME (answer,fields,p,flight) <=>
  ws = rp_archive answer fields p flight /\ frg_issued flight
Proof
  reverse eq_tac
  >- (rw[rp_archive_def] >>
      simp[frg_read_archive_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_fields_append]) >>
  Cases_on `ws` >> simp[frg_read_archive_def] >>
  Cases_on `t` >> simp[frg_read_archive_def,AllCaseEqs(),rp_parse_exact] >>
  rpt strip_tac >> imp_res_tac take_fields_sound >> gvs[rp_archive_def]
QED

Theorem frg_read_archive_roundtrip[simp]:
  frg_issued flight ==>
  frg_read_archive (rp_archive answer fields p flight) = SOME (answer,fields,p,flight)
Proof simp[frg_read_archive_exact]
QED
