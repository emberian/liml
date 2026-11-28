Theory residentChartWords
Ancestors
  residentChartTermWords conversionScriptRows capsuleWords capsuleWire natFrames
  list pair option

(* Channel words frame the postfix program. Constants, keys and field
   numbers may have the same numerical values as program instructions. *)
Definition dc_channel_words_def:
  dc_channel_words (name,prog) = name :: csw_block (dc_pack_term prog)
End

Definition dc_read_channel_def:
  dc_read_channel [] = NONE /\
  dc_read_channel (name::ws) =
    case csw_get_block ws of NONE => NONE | SOME (tape,more) =>
    case dc_parse_term tape of NONE => NONE | SOME prog => SOME ((name,prog),more)
End

(* Counts precede the three collections. A history row owns its width,
   which also permits successive frames with different row shapes. *)
Definition dc_chart_words_def:
  dc_chart_words scope domain channels history =
    scope :: LENGTH domain :: LENGTH channels :: LENGTH history ::
      (domain ++ FLAT (MAP dc_channel_words channels) ++ FLAT (MAP csw_block history))
End

Definition dc_read_chart_def:
  dc_read_chart (scope::nd::nc::nh::ws) =
    (case take_fields nd ws of NONE => NONE | SOME (domain,s) =>
     case oi_read_rows dc_read_channel nc s of NONE => NONE | SOME (channels,t) =>
     case oi_read_rows csw_get_block nh t of NONE => NONE | SOME (history,rest) =>
     SOME ((scope,domain,channels,history),rest)) /\
  dc_read_chart _ = NONE
End

Triviality dc_fields_exact:
  take_fields n ws = SOME (xs,rest) <=> n = LENGTH xs /\ ws = xs ++ rest
Proof metis_tac[take_fields_sound,take_fields_append]
QED

Triviality dc_history_exact:
  !n ws history rest. oi_read_rows csw_get_block n ws = SOME (history,rest) <=>
    n = LENGTH history /\ ws = FLAT (MAP csw_block history) ++ rest
Proof irule oi_rows_exact >> simp[csw_get_block_exact]
QED

Triviality dc_channels_exact:
  !n ws channels rest. oi_read_rows dc_read_channel n ws = SOME (channels,rest) <=>
    n = LENGTH channels /\ ws = FLAT (MAP dc_channel_words channels) ++ rest
Proof
  irule oi_rows_exact >> Cases >> Cases >> simp[dc_read_channel_def,dc_channel_words_def] >>
  simp[AllCaseEqs(),csw_get_block_exact,dc_parse_term_exact] >> metis_tac[]
QED

Theorem dc_read_chart_exact:
  !ws scope domain channels history rest.
  dc_read_chart ws = SOME ((scope,domain,channels,history),rest) <=>
  ws = dc_chart_words scope domain channels history ++ rest
Proof
  Cases >> simp[dc_read_chart_def,dc_chart_words_def] >>
  Cases_on `t` >> simp[dc_read_chart_def] >>
  Cases_on `t'` >> simp[dc_read_chart_def] >>
  Cases_on `t` >> simp[dc_read_chart_def,AllCaseEqs(),dc_fields_exact,dc_history_exact,dc_channels_exact] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem dc_read_chart_words[simp]:
  dc_read_chart (dc_chart_words scope domain channels history ++ rest) =
    SOME ((scope,domain,channels,history),rest)
Proof simp[dc_read_chart_exact]
QED
