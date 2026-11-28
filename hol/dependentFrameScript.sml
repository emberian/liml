Theory dependentFrame
Ancestors
  dependentFrameKey dependentFrameBranch dependentFrameDemand dependentFrameWarrant
  requestGrowthCover requestTransport residentConvertedTyping residentCalculus
  residentChecker list pair option arithmetic

(* Actions: 0 capture a normalization cut; 1 resume a key cut; 2 send the
   warrant and suspend; 3 consume an actual reply to the recorded offer. *)
Definition df_required_def:
  df_required (phase:num) mode i old fresh ds ss vs start pre post l r w a B =
    let keys = df_term_facts l ++ df_term_facts r in
    if phase = 0 then keys else
    let ground = if phase = 2 then keys else
          df_request_facts l r B (df_rows mode i old fresh ds ss) in
    case df_lookup mode i old ds of NONE => ground | SOME row =>
      ground ++ df_warrant_facts vs start pre post l w row ++
      (if phase = 2 then [] else df_reply_facts vs start pre post l a row)
End

Definition df_facts_report_def:
  df_facts_report (missing:(num # num # num) list) =
    6 :: LENGTH missing :: FLAT (MAP (\(root,key,value). [root;key;value]) missing)
End

(* An issued frame must match the entire sent packet, including both
   ticket values and the whole clock, before the new reply can be used. *)
Definition df_tape_ok_def:
  df_tape_ok phase k tape mode i old ds vs start pre post l r w <=>
    if phase = 0n then tape = [] /\ df_cut k (df_prefix k l) vs l r else
    df_cut k (TAKE k tape) vs l r /\
    if phase = 3 then
      case df_lookup mode i old ds of NONE => F | SOME row =>
        DROP k tape = df_offer vs start pre post l w row
    else LENGTH tape = k
End

(* This guard is independent of the receiver's fact cut. The finite syntax
   manifest checks whether any fact table can type the archived source. A
   typed program may still need concrete live facts before the vat runs it. *)
Definition df_prepare_def:
  df_prepare phase k tape mode i old fresh ds ss vs start pre post l r w B =
    if 3 < phase \/ 2 < mode then [2n] else
    if k = 0 \/ SUC (LENGTH vs) < k \/ (1 < phase /\ mode = 0) then [0] else
    if ~rg_shape old fresh ds ss \/ ~df_tape_ok phase k tape mode i old ds vs start pre post l r w
    then [0] else
    let G = MAP (K RNat) vs in
    if ~(df_shape G l RNat /\ df_shape G r RNat) then [0] else
    if phase = 0 then [1] else
    if ~df_suffix k vs l r then [0] else
    let ground = df_request_facts l r B (df_rows mode i old fresh ds ss) in
    if cv_wft (rc_admits ground) (rq_context l vs) B then
      df_select mode i old fresh ds ss ground vs l B
    else [0]
End

Definition df_pending_def:
  df_pending (xs:num list) <=> case xs of [] => F | h::t => h = 3
End

Definition df_emit_def:
  df_emit phase k mode i old ds vs start pre post l w a =
    if phase = 0n then 5 :: df_prefix k l else if mode = 0 then [1] else
    case df_lookup mode i old ds of NONE => [0] | SOME row =>
      if phase = 2 then 7 :: df_offer vs start pre post l w row
      else df_value vs start pre post l w a row
End

(* A malformed source or an incompatible seam cannot be repaired by a
   donation of facts. A missing donor is a genuine further suspension. No
   callback is evaluated on the evidence-missing path. *)
Definition df_run_def:
  df_run phase k tape mode i old fresh ds ss fs vs start pre post l r w a B =
    let status = df_prepare phase k tape mode i old fresh ds ss vs start pre post l r w B in
    if status = [1] \/ df_pending status then
      let missing = df_missing fs (df_required phase mode i old fresh ds ss vs start pre post l r w a B) in
      if NULL missing then
        if status = [1] then df_emit phase k mode i old ds vs start pre post l w a
        else status
      else df_facts_report missing
    else status
End
