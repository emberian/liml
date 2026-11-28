Theory replyProtocolObservation
Ancestors
  replyProtocolCut replyProtocol dependentFrameDemand residentCalculus requestTransport
  list rich_list pred_set pair option

(* Public inspection renders a type at the *actual* lexical cut. Two
   syntactically different index terms may identify the same next question. *)
Datatype:
  rpo_event = RPOField ((num # num) option)
            | RPOResult ((num # num) option) num
End

Datatype:
  rpo_screen = RPOInvalid | RPONeeds ((num # num # num) list) | RPOOpen rpo_event
End

Definition rpo_address_def[simp]:
  rpo_address vs RNat = NONE /\
  rpo_address vs (RGround r k) = SOME (rc_eval (rq_env vs) r,rc_eval (rq_env vs) k)
End

Definition rpo_event_def[simp]:
  rpo_event vs (RPField A p) = RPOField (rpo_address vs A) /\
  rpo_event vs (RPValue A v) = RPOResult (rpo_address vs A) v
End

Definition rpo_screen_def[simp]:
  rpo_screen vs RPBad = RPOInvalid /\
  rpo_screen vs (RPGap hs) = RPONeeds hs /\
  rpo_screen vs (RPWait A) = RPOOpen (RPOField (rpo_address vs A)) /\
  rpo_screen vs (RPYield A v) = RPOOpen (RPOResult (rpo_address vs A) v)
End

(* A certificate for arbitrary replacement fact tables at a pinned input
   history. Order matters because a partial address list can be inspected. *)
Definition rpo_describe_def:
  rpo_describe G vs p xs =
    if rp_check_code G p then
      case rp_walk (p,vs) xs of NONE => NONE | SOME ((q,ws),ds) =>
        let (h,es) = rp_peek q ws in SOME (rpo_event ws h,nub (ds ++ es))
    else NONE
End

Definition rpo_at_def:
  rpo_at fs NONE = RPOInvalid /\
  rpo_at fs (SOME (event,demand)) =
    let missing = FILTER (λf. ~MEM f fs) demand in
    if NULL missing then RPOOpen event else RPONeeds missing
End

Theorem rpo_walk_environment:
  !xs p vs q ws ds. rp_walk (p,vs) xs = SOME ((q,ws),ds) ==> ws = REVERSE xs ++ vs
Proof
  Induct >- simp[rp_walk_def] >>
  rpt gen_tac >> simp[rp_walk_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  PairCases_on `mid` >> gvs[rp_step_def,AllCaseEqs()] >> res_tac >> gvs[]
QED

Theorem rpo_adequate:
  rpo_at fs (rpo_describe G vs p xs) =
    rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs)
Proof
  Cases_on `rp_check_code G p` >> simp[rpo_describe_def,rp_view_def,rpo_at_def] >>
  Cases_on `rp_walk (p,vs) xs` >> simp[rpo_at_def] >> PairCases_on `x` >>
  imp_res_tac rpo_walk_environment >> gvs[] >>
  Cases_on `rp_peek x0 (REVERSE xs ++ vs)` >> Cases_on `q` >>
  simp[rpo_at_def,df_missing_def] >> rw[]
QED

Definition rpo_needs_def[simp]:
  rpo_needs NONE = [] /\ rpo_needs (SOME (e,ds)) = ds
End

Triviality rpo_filter_cover:
  set ds SUBSET set fs ==> FILTER (λf. ~MEM f fs) ds = []
Proof simp[FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF]
QED

Triviality rpo_at_empty:
  !ds. rpo_at [] (SOME (e,ds)) = if ds = [] then RPOOpen e else RPONeeds ds
Proof
  gen_tac >> simp[rpo_at_def,FILTER_T,ETA_THM,NULL_EQ]
QED

Triviality rpo_at_full:
  set ds SUBSET set fs ==> rpo_at fs (SOME (e,ds)) = RPOOpen e
Proof simp[rpo_at_def,rpo_filter_cover]
QED

(* Two concrete experiments suffice for this observer. Empty authority
   exposes the exact ordered missing list; the union of both supports
   exposes the next type and returned value, if any. *)
Theorem rpo_two_cuts:
  (rpo_at [] a = rpo_at [] b /\
   rpo_at (rpo_needs a ++ rpo_needs b) a = rpo_at (rpo_needs a ++ rpo_needs b) b) <=>
  a = b
Proof
  Cases_on `a` >> TRY (PairCases_on `x`) >>
  Cases_on `b` >> TRY (PairCases_on `x`) >>
  simp[rpo_at_empty,rpo_at_full,Once rpo_at_def] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem rpo_fully_abstract_at_prefix:
  (!fs. rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs) =
        rpo_screen (REVERSE ys ++ ws) (rp_inspect H ws q ys fs)) <=>
  rpo_describe G vs p xs = rpo_describe H ws q ys
Proof rewrite_tac[GSYM rpo_adequate] >> metis_tac[rpo_two_cuts]
QED

(* Editors may replace the residual source. Inspecting all future inputs
   observes precisely the family of these descriptors. This comparison allows
   clocks and lexical environments to differ on the two sides. *)
Theorem rpo_all_suffixes:
  (!more fs. rpo_screen (REVERSE (xs ++ more) ++ vs) (rp_inspect G vs p (xs ++ more) fs) =
             rpo_screen (REVERSE (ys ++ more) ++ ws) (rp_inspect H ws q (ys ++ more) fs)) <=>
  !more. rpo_describe G vs p (xs ++ more) = rpo_describe H ws q (ys ++ more)
Proof metis_tac[rpo_fully_abstract_at_prefix]
QED
