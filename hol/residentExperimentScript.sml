Theory residentExperiment
Ancestors replyAdaptive replyProtocolObservation option list rich_list pair arithmetic

(* Four registers retain the shape, root, key and result of the last screen.
   Zero denotes an empty register bank. Tags 1..6 denote invalid, needs,
   Nat field, Ground field, Nat result and Ground result, respectively. *)
Definition reo_regs_def:
  reo_regs RPOInvalid = (1n,0n,0n,0n) /\
  reo_regs (RPONeeds _) = (2,0,0,0) /\
  reo_regs (RPOOpen (RPOField NONE)) = (3,0,0,0) /\
  reo_regs (RPOOpen (RPOField (SOME (r,k)))) = (4,r,k,0) /\
  reo_regs (RPOOpen (RPOResult NONE v)) = (5,0,0,v) /\
  reo_regs (RPOOpen (RPOResult (SOME (r,k)) v)) = (6,r,k,v)
End

Definition reo_slot_def:
  reo_slot s (tag,r,k,v) =
   if s = 0 then SOME tag
   else if s = 1 /\ (tag = 4 \/ tag = 6) then SOME r
   else if s = 2 /\ (tag = 4 \/ tag = 6) then SOME k
   else if s = 3 /\ (tag = 5 \/ tag = 6) then SOME v else NONE
End

(* Selectors 1..4 read the saved screen; 5..8 read the live one.
   An absent typed slot takes the false arm. Selector zero always matches. *)
Definition reo_guard_def:
  reo_guard sel n old now =
    if sel = 0 then T
    else if sel <= 4 then reo_slot (sel-1) old = SOME n
    else reo_slot (sel-5) now = SOME n
End

(* Send a literal, current key, saved key, or saved result. Donations use
   exactly the grounded address observed on the specified screen. *)
Definition reo_act_def:
  reo_act (opn:num,arg:num) (otag,orr,okey,oval) (tag,r,k,v) =
    if opn = 0 then SOME (RPASend arg)
    else if opn = 1 /\ (tag = 4 \/ tag = 6) then SOME (RPASend k)
    else if opn = 2 /\ (otag = 4 \/ otag = 6) then SOME (RPASend okey)
    else if opn = 3 /\ (otag = 5 \/ otag = 6) then SOME (RPASend oval)
    else if opn = 4 /\ tag = 4 then SOME (RPADonate [(r,k,arg)])
    else if opn = 5 /\ tag = 4 then SOME (RPADonate [(r,k,k)])
    else if opn = 6 /\ otag = 4 then SOME (RPADonate [(orr,okey,okey)])
    else NONE
End

Definition reo_choose_def:
  reo_choose (sel,n,yes,no) old h =
    let now = reo_regs h in reo_act (if reo_guard sel n old now then yes else no) old now
End

(* Refused ground sends name the missing local fact. Other sends require an
   open field. A register fault and a refusal leave the failing PC retryable. *)
Definition reo_refused_def:
  reo_refused (RPOOpen (RPOField (SOME (r,k)))) (RPASend w) = [4n;r;k;w] /\
  reo_refused _ _ = [5]
End

Definition reo_run_def:
  reo_run view [] old st = ([view st],0n,old,st,[]:num list) /\
  reo_run view (row::rows) old st =
    let h = view st in case reo_choose row old h of
      NONE => ([h],0,old,st,[3])
    | SOME action => case rpa_next st h action of
      NONE => ([h],0,old,st,reo_refused h action)
    | SOME next =>
       let (seen,count,bank,last,err) = reo_run view rows (reo_regs h) next
       in (h::seen,SUC count,bank,last,err)
End

Definition reo_old_def:
  reo_old init [] = init /\ reo_old init (h::hs) = reo_regs h
End

Definition reo_policy_def:
  reo_policy init row [] = RPADonate [] /\
  reo_policy init row (h::hist) =
    case reo_choose row (reo_old init hist) h of NONE => RPADonate [] | SOME a => a
End

Theorem reo_policy_adequate:
  !rows st hist seen count bank last err.
    reo_run view rows (reo_old init hist) st = (seen,count,bank,last,err) /\ err <> [3] ==>
    seen = rpa_play view st hist (MAP (reo_policy init) rows)
Proof
  Induct >> simp[reo_run_def,rpa_play_def] >> rpt gen_tac >>
  simp[reo_policy_def,LET_THM] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[] >>
  Cases_on `reo_run view rows (reo_regs (view st)) x'` >> PairCases_on `r` >> gvs[] >>
  metis_tac[reo_old_def]
QED

Triviality reo_refusal_nonempty[simp]:
  !h a. reo_refused h a <> []
Proof ho_match_mp_tac reo_refused_ind >> simp[reo_refused_def]
QED

Theorem reo_seen_nonempty:
  FST (reo_run view rows old st) <> []
Proof
  Cases_on `rows` >> simp[reo_run_def,LET_THM] >>
  BasicProvers.every_case_tac >> simp[] >>
  Cases_on `reo_run view t (reo_regs (view st)) x'` >> PairCases_on `r` >> simp[]
QED

Theorem reo_run_append:
  !rows old st seen count bank last.
    reo_run view rows old st = (seen,count,bank,last,[]) ==>
    !more ys n b u err. reo_run view more bank last = (ys,n,b,u,err) ==>
      reo_run view (rows ++ more) old st = (FRONT seen ++ ys,count+n,b,u,err)
Proof
  Induct >> simp[reo_run_def,LET_THM] >> rpt gen_tac >>
  BasicProvers.TOP_CASE_TAC >> simp[] >> BasicProvers.TOP_CASE_TAC >> simp[] >>
  Cases_on `reo_run view rows (reo_regs (view st)) x'` >> PairCases_on `r` >> gvs[] >>
  `q <> []` by metis_tac[reo_seen_nonempty,pairTheory.FST] >>
  rpt strip_tac >>
  `reo_run view (rows ++ more) (reo_regs (view st)) x' = (FRONT q ++ ys,r0+n,b,u,err)`
     by metis_tac[] >>
  pop_assum SUBST1_TAC >> Cases_on `q` >> gvs[]
QED
