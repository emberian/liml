Theory generativeDemandExecution
Ancestors generativeDemandTranslation generativeFrameRosterTranslation generativeDemandTransfer
          generativeDemandWire generativeDemandCut generativeDemandCodec generativeDemand
          generativeFrameWire ml_translator
Libs preamble

Theorem gdw_preserves_services:
  opn <> 4 /\ opn <> 5 /\ opn <> 6 ==>
  (AppReturns (LIST_TYPE NUM (opn::words)) gdw_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (opn::words)) gfr_service_v (LIST_TYPE NUM out))
Proof simp[gdw_returns_exact,gfr_returns_exact,gdw_existing]
QED

Triviality gdw_done:
  gdw_emit im s = [8;c;k;0;w] <=> s = GDDone c k w
Proof Cases_on `s` >> simp[gdw_emit_def,gdw_pending_def,gd_observe_def]
QED

(* A terminal word row characterizes a play of the decoded authored control
   tree, including every independent ordinary answer, every installed read,
   and the lexical ownership checks on the initial cut and the dormant arms. *)
Theorem gdw_native_source_play:
  AppReturns (LIST_TYPE NUM (4::(gfw_put_rows fs ++ gdw_put_image (home,rows,events,words))))
    gdw_wire_v (LIST_TYPE NUM [8;c;k;0;w]) <=>
  ?tree env. gd_authored_block tree /\ words = gd_put_tree tree /\ gf_scope rows [] = SOME env /\
    home <= 1 /\ EVERY gd_slot_ok env /\ gd_check T env env tree /\
    gd_plays fs T env env home tree events (c,k,w)
Proof
  simp[gdw_returns_exact,gdw_open_words,gdw_done,gdw_run_def,AllCaseEqs(),gd_received_play_exact,
       gd_get_tree_exact] >> metis_tac[]
QED

(* The historical debt quote accounts for restoring the old prefix. A
   newly supplied event still runs against the recipient's installation. *)
Theorem gdw_native_transfer:
  gdw_pending (gdw_run old im) /\
  AppReturns (LIST_TYPE NUM (4::(gfw_put_rows old ++ gdw_put_image im)))
    gdw_wire_v (LIST_TYPE NUM offered) ==>
  ALL_DISTINCT (gdt_missing fs im) /\
  (AppReturns (LIST_TYPE NUM (6::(gfw_put_rows fs ++ gdw_put_image im)))
     gdw_wire_v (LIST_TYPE NUM quote) <=> quote = 9::gfw_put_rows (gdt_missing fs im)) /\
  (AppReturns (LIST_TYPE NUM (5::tag::raw::warrant::(gfw_put_rows (extra ++ fs) ++ offered)))
     gdw_wire_v (LIST_TYPE NUM out) <=>
   out = if set (gdt_missing fs im) SUBSET set extra then
     gdw_emit (gdw_append im (tag,raw,warrant))
              (gd_step (extra ++ fs) (gdw_run old im) (tag,raw,warrant))
   else [2])
Proof
  PURE_REWRITE_TAC [gdw_returns_exact] >> strip_tac >>
  qpat_x_assum `_ = offered` (SUBST1_TAC o SYM) >> simp[gdt_missing_distinct] >>
  conj_tac
  >- (PURE_REWRITE_TAC [gdw_quote_words] >> drule_then assume_tac gdt_quote >> simp[] >> metis_tac[]) >>
  mp_tac gdt_next_event >> simp[] >> metis_tac[]
QED
