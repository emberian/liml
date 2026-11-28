Theory dependentCoordinate
Ancestors
  dependentCoordinateProgram dependentCoordinateFiber dependentCoordinateAuthority
  dependentFrame dependentFrameDemand dependentFrameWarrant list pair option arithmetic

(* The authored program can inspect the old reply, the actual six dispatch
   fields, selection address, captured prefix, lexical values and archived
   rows. Only the first field varies over this inverse-image calculation. *)
Definition dc_context_def:
  dc_context n tape mode sel vs history (x:num) =
    (x::(DROP n tape ++ [mode;sel])) :: TAKE n tape :: vs :: history
End

Definition dc_ambiguous_def:
  dc_ambiguous (candidates:num list) (channels:num list) =
    [13;LENGTH candidates;LENGTH channels] ++ candidates ++ channels
End

(* Modern measurements have their own statement space. For a singleton
   compute both sets of missing facts in one pass. Retain the old candidate
   itself for the return; a current measurement is never used as an old
   ticket simply because the two numerals happen to be equal. *)
Definition dc_answer_def:
  dc_answer image channels history obs fs n tape mode sel old fresh donors seams vs start pre post l r w B candidates =
    let ctx = dc_context n tape mode sel vs history ;
        modern = dc_observation_facts image obs ;
        needed = case candidates of
          [x] => modern ++ df_required 3 mode sel old fresh donors seams vs start pre post l r w x B
        | _ => modern ;
        missing = df_missing fs needed
    in if NULL missing then
         case candidates of
           [] => [12]
         | [x] => df_run 3 n tape mode sel old fresh donors seams fs vs start pre post l r w x B
         | _ => dc_ambiguous candidates (dc_discriminators ctx candidates channels obs)
       else df_facts_report missing
End

(* The wire decoder passes the entire original, canonically decoded image
   in `image`. It includes the namespace, chart program, domain, archived
   rows and the issued frame. A receiver supplies only observations and
   live facts. The same input bytes therefore bind every modern statement. *)
Definition dc_serve_def:
  dc_serve action image (scope:num) domain channels history obs fs n tape mode sel
           old fresh donors seams vs start pre post l r w B =
    if 1 < action then [2n] else
    if NULL channels \/ ~ALL_DISTINCT domain \/ ~ALL_DISTINCT (MAP FST channels)
    then [0] else
    if df_prepare 3 n tape mode sel old fresh donors seams vs start pre post l r w B <> [1]
    then [0] else
    if action = 0 then
      if ~NULL obs then [0] else
      let issued = df_run 2 n (TAKE n tape) mode sel old fresh donors seams fs vs start pre post l r w 0 B in
      if issued = 7 :: DROP n tape then 11 :: image else
        case issued of 6::needs => issued | _ => [0]
    else if dc_chart_ok domain channels obs then
      let candidates = dc_candidates (dc_context n tape mode sel vs history) domain channels obs in
      dc_answer image channels history obs fs n tape mode sel old fresh donors seams vs start pre post l r w B candidates
    else [0]
End
