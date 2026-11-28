Theory generativeDemandWire
Ancestors generativeDemandCut generativeDemandCodec generativeDemand generativeFrameRosterWire generativeFrameWire
          interactionResidentParts list pair option

(* Image = home, original lexical declarations, completed event prefix,
   checked branch program. The recipient supplies the current read grants. *)
Definition gdw_get_image_def:
  gdw_get_image = ird_pair ird_word
    (ird_pair gfw_get_rows (ird_pair gfw_get_rows (ird_list ird_word)))
End
Definition gdw_put_image_def:
  gdw_put_image = iwr_pair iwr_word
    (iwr_pair gfw_put_rows (iwr_pair gfw_put_rows (iwr_list iwr_word)))
End
Theorem gdw_image_exact:
  ird_exact gdw_get_image gdw_put_image
Proof
  rw[gdw_get_image_def,gdw_put_image_def] >>
  rpt (irule ird_pair_exact >> conj_tac) >> simp[gfw_rows_exact,ird_word_exact,ird_list_exact]
QED

Definition gdw_run_def:
  gdw_run grants (home,rows,prefix,code) =
    case gd_get_tree code of NONE => GDBad | SOME tree =>
      gd_replay grants (gd_start rows home tree) prefix
End

Definition gdw_append_def:
  gdw_append (home,rows,prefix,code) e = (home,rows,prefix ++ [e],code)
End
Theorem gdw_run_append:
  gdw_run grants (gdw_append image e) = gd_step grants (gdw_run grants image) e
Proof
  PairCases_on `image` >> PairCases_on `e` >>
  simp[gdw_run_def,gdw_append_def] >>
  CASE_TAC >> simp[gd_replay_append,gd_replay_def,gd_step_def]
QED

Definition gdw_pending_def:
  gdw_pending (GDAsk c env i a w ways) = T /\
  gdw_pending (GDRead c env ext a w y n) = T /\
  gdw_pending _ = F
End
Definition gdw_emit_def:
  gdw_emit image s =
    if gdw_pending s then gd_observe s ++ gdw_put_image image else gd_observe s
End

(* A captured status header is checked against the whole prefix at THIS cut.
   Loss of an already used method grant returns denial before the next event. *)
Definition gdw_restore_def:
  gdw_restore e grants header image =
    let old = gdw_run grants image in
    if gd_observe old = [2] then [2] else
    if gdw_pending old /\ header = gd_observe old then
      gdw_emit (gdw_append image e) (gd_step grants old e)
    else [0]
End

(* The canonical unrestricted transcript contains only reads that were
   reached on the recorded branch. Ignore its value on an invalid history. *)
Definition gdw_debts_def:
  gdw_debts grants (home,rows,events,code) =
    case gd_get_tree code of NONE => [0] | SOME tree =>
    let trace = gd_transcript (gd_start rows home tree) events in
    case FST trace of
      GDBad => [0] | GDRevoked => [0]
    | _ => 9::gfw_put_rows (df_missing grants (SND trace))
End

Definition gdw_wire_def:
  gdw_wire (4::data) =
    (case gfw_get_rows data of NONE => [0] | SOME (grants,words) =>
      case gdw_get_image words of SOME (image,[]) =>
        gdw_emit image (gdw_run grants image) | _ => [0]) /\
  gdw_wire (5::tag::raw::warrant::data) =
    (case gfw_get_rows data of
       SOME (grants,s::c::k::t::w::words) =>
         (case gdw_get_image words of SOME (image,[]) =>
            gdw_restore (tag,raw,warrant) grants [s;c;k;t;w] image | _ => [0])
       | _ => [0]) /\
  gdw_wire (6::data) =
    (case gfw_get_rows data of NONE => [0] | SOME (grants,words) =>
      case gdw_get_image words of SOME (image,[]) => gdw_debts grants image | _ => [0]) /\
  gdw_wire other = gfr_service other
End

Theorem gdw_existing:
  n <> 4 /\ n <> 5 /\ n <> 6 ==> gdw_wire (n::words) = gfr_service (n::words)
Proof Cases_on `words` >> simp[gdw_wire_def] >> rpt CASE_TAC >> simp[gdw_wire_def]
QED

Theorem gdw_open_words:
  gdw_wire (4::(gfw_put_rows grants ++ gdw_put_image image)) = gdw_emit image (gdw_run grants image)
Proof
  `gfw_get_rows (gfw_put_rows grants ++ gdw_put_image image) = SOME (grants,gdw_put_image image)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gdw_get_image (gdw_put_image image) = SOME (image,[])`
    by simp[REWRITE_RULE [ird_exact_def] gdw_image_exact] >>
  simp[gdw_wire_def]
QED

Theorem gdw_quote_words:
  gdw_wire (6::(gfw_put_rows grants ++ gdw_put_image image)) = gdw_debts grants image
Proof
  `gfw_get_rows (gfw_put_rows grants ++ gdw_put_image image) = SOME (grants,gdw_put_image image)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gdw_get_image (gdw_put_image image) = SOME (image,[])`
    by simp[REWRITE_RULE [ird_exact_def] gdw_image_exact] >>
  simp[gdw_wire_def]
QED

Theorem gdw_step_words:
  gdw_wire (5::tag::raw::warrant::(gfw_put_rows grants ++
    [s;c;k;t;w] ++ gdw_put_image image)) =
    gdw_restore (tag,raw,warrant) grants [s;c;k;t;w] image
Proof
  `gfw_get_rows (gfw_put_rows grants ++ ([s;c;k;t;w] ++ gdw_put_image image)) =
     SOME (grants,[s;c;k;t;w] ++ gdw_put_image image)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gdw_get_image (gdw_put_image image) = SOME (image,[])`
    by simp[REWRITE_RULE [ird_exact_def] gdw_image_exact] >>
  PURE_REWRITE_TAC [gdw_wire_def,GSYM APPEND_ASSOC] >> asm_rewrite_tac[] >> simp[]
QED

Theorem gdw_pending_step:
  gdw_pending state ==>
  gdw_wire (5::tag::raw::warrant::(gfw_put_rows grants ++ gdw_emit image state)) =
    gdw_restore (tag,raw,warrant) grants (gd_observe state) image
Proof
  Cases_on `state` >> simp[gdw_pending_def,gdw_emit_def,gd_observe_def] >>
  metis_tac[gdw_step_words,APPEND_ASSOC]
QED

Theorem gdw_restore_admitted:
  gdw_pending (gdw_run now image) /\ header = gd_observe (gdw_run now image) ==>
  gdw_restore event now header image =
    gdw_emit (gdw_append image event) (gd_step now (gdw_run now image) event)
Proof Cases_on `gdw_run now image` >> simp[gdw_pending_def,gdw_restore_def,gd_observe_def,LET_THM]
QED

(* A valid old offer needs its original observation to survive at the new cut.
   The actual prefix, clock site, program and both captured operands participate
   in replay; the fresh independently supplied event alone extends the image. *)
Theorem gdw_resume_cut:
  gdw_pending (gdw_run old image) /\ gdw_pending (gdw_run now image) /\
  gd_observe (gdw_run now image) = gd_observe (gdw_run old image) ==>
  gdw_wire (5::tag::raw::warrant::(gfw_put_rows now ++
    gdw_wire (4::(gfw_put_rows old ++ gdw_put_image image)))) =
  gdw_emit (gdw_append image (tag,raw,warrant)) (gdw_run now (gdw_append image (tag,raw,warrant)))
Proof
  strip_tac >> PURE_REWRITE_TAC [gdw_open_words,gdw_run_append] >>
  qpat_x_assum `gdw_pending (gdw_run old image)` (fn th => PURE_REWRITE_TAC [MATCH_MP gdw_pending_step th]) >>
  irule gdw_restore_admitted >> simp[]
QED

Theorem gdw_revoke_cut:
  gdw_pending (gdw_run old image) /\ gdw_run now image = GDRevoked ==>
  gdw_wire (5::tag::raw::warrant::(gfw_put_rows now ++
    gdw_wire (4::(gfw_put_rows old ++ gdw_put_image image)))) = [2]
Proof
  strip_tac >> PURE_REWRITE_TAC [gdw_open_words] >>
  qpat_x_assum `gdw_pending (gdw_run old image)` (fn th => PURE_REWRITE_TAC [MATCH_MP gdw_pending_step th]) >>
  simp[gdw_restore_def,gd_observe_def]
QED
