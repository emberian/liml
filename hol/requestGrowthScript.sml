Theory requestGrowth
Ancestors
  requestGrowthCover requestGrowthSeam requestKeyNormal requestTicketMove
  requestTransport residentConvertedTyping residentCalculus residentChecker
  list pair alist option

(* A row is the successor's clock word and its open callback. The two shores
   have separate names. Missing donor rows are requests at the fresh shore. *)
Definition rg_keys_def:
  rg_keys fs vs l r B <=>
    cv_decide fs (MAP (K RNat) vs) l RNat /\
    cv_decide fs (MAP (K RNat) vs) r RNat /\
    rq_key_nf (LENGTH vs) l = rq_key_nf (LENGTH vs) r /\
    cv_wft (rc_admits fs) (rq_context l vs) B
End

(* An unsupplied fresh endpoint has no seam that can be checked yet. The
   shape check guarantees that every old endpoint referenced here exists. *)
Definition rg_agrees_def:
  rg_agrees ok old donors seam <=>
    case ALOOKUP donors (SND seam) of
      NONE => T
    | SOME newRow =>
        case ALOOKUP old (FST seam) of NONE => F | SOME oldRow => ok oldRow newRow
End

Definition rg_first_bad_def:
  rg_first_bad p [] = NONE /\
  rg_first_bad p (s::ss) = if p s then rg_first_bad p ss else SOME s
End

Definition rg_plan_def:
  rg_plan body_ok ok old fresh donors seams =
    if EVERY (\b. body_ok (SND (SND b))) (old ++ donors) then
      case rg_first_bad (rg_agrees ok old donors) seams of
        SOME (i,j) => [4;i;j] |
        NONE => let holes = rg_missing fresh donors in
          if NULL holes then [1] else 3::holes
    else [0n]
End

Definition rg_fresh_def:
  rg_fresh body_ok ok resume selected old fresh donors seams =
    if MEM selected fresh then
      case ALOOKUP donors selected of
        NONE => [3;selected] |
        SOME branch =>
          if body_ok (SND branch) then
            case rg_first_bad (\s. SND s <> selected \/ rg_agrees ok old donors s) seams of
              NONE => resume branch | SOME (i,j) => [4;i;j]
          else [0]
    else [0n]
End

Definition rg_resume_def:
  rg_resume fs vs start pre post l r w a B branch =
    rq_move fs vs start pre (post ++ FST branch) l r w a (SND branch) B
End

Definition rg_run_def:
  rg_run mode selected old fresh donors seams fs vs start pre post l r w a B =
    if 2n < mode then [2n] else
    if rg_shape old fresh donors seams /\ rg_keys fs vs l r B then
      let body_ok = rg_body_ok fs vs l B ;
          ok = rg_seam_ok fs vs l B ;
          resume = rg_resume fs vs start pre post l r w a B
      in if mode = 0 then rg_plan body_ok ok old fresh donors seams
         else if mode = 1 then
           case ALOOKUP old selected of NONE => [0] | SOME branch => resume branch
         else rg_fresh body_ok ok resume selected old fresh donors seams
    else [0]
End
