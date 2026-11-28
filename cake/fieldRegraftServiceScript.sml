Theory fieldRegraftService
Ancestors
  fieldRegraftWalk fieldRegraftFlight fieldRegraftWords replyProtocolService replyProtocolCut
  replyProtocol dependentFrameDemand calculusPacketCanonical calculusWire list rich_list pair option pred_set

(* Gather only the checks along this particular prefix and its next question
   or return. The boolean says whether the protocol is still open there. *)
Definition frg_path_def:
  frg_path env p xs =
    case rp_walk (p,env) xs of NONE => NONE | SOME ((q,ws),ds) =>
      let (h,es) = rp_peek q ws in
        SOME ((case h of RPField A tail => T | RPValue A v => F),ds ++ es)
End

Definition frg_debt_def:
  frg_debt (shore:num) ds = 43n :: shore :: LENGTH ds :: rc_write_facts ds
End

Definition frg_success_def:
  frg_success (ys:num list) out = 40n :: LENGTH ys :: (ys ++ out)
End

(* Both the flight and the mapped field history have to hold at the new
   cut. Compute their joint outstanding obligations before returning an
   ordinary opcode-32 checkpoint. Authorship of a map grants no fact. *)
Definition frg_target_def:
  frg_target fs program oldReceipt oldState past answer q flight
              (G,env,receipt,need) =
    if ~rp_check_code G q then [41n;4] else
    case frw_walk program 0 oldReceipt receipt oldState (q,env) past of
      FRWStop index why => [42;index;why]
    | FRWMoved ys fieldNeed =>
        case frg_path env q ys of NONE => [41;4] | SOME (openQ,support) =>
          let debt = df_missing fs (need ++ support) in
          if NULL debt then frg_success ys (rp_present G env fs answer ys q flight receipt)
          else frg_debt 1 debt
End

(* The anchor is source-side: key, port, warrant and pulled reply. Independent
   authenticated runs may carry this question along different clock words,
   present different answers at the far port, and compute different results. *)
Definition frg_serve_def:
  frg_serve historical fs program a past p flight b q target =
    case frg_flight flight a of NONE => [41n;0] | SOME (G,env,origin,r,need) =>
    if ~rp_check_code G p then [41;1] else
    case frg_path env p past of
      SOME (T,historyNeed) =>
        (let gap = df_missing historical (need ++ historyNeed) in
         if ~NULL gap then frg_debt 0 gap else
         case frg_flight target b of NONE => [41;2] | SOME (H,ws,origin',s,more) =>
           if origin <> origin' then [41;3] else
           frg_target fs program r (p,env) past b q target (H,ws,s,more))
    | _ => [41;1]
End

Definition frg_wire_def:
  frg_wire input = frg_wire_with frg_serve input
End

Theorem frg_path_open:
  frg_path env p xs = SOME (T,need) <=>
  ?q ws ds A tail es. rp_walk (p,env) xs = SOME ((q,ws),ds) /\
    rp_peek q ws = (RPField A tail,es) /\ need = ds ++ es
Proof
  Cases_on `rp_walk (p,env) xs` >- simp[frg_path_def] >>
  PairCases_on `x` >> simp[frg_path_def,LET_THM] >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >> simp[] >> metis_tac[]
QED

Theorem frg_path_wait:
  rp_check_code G p /\ frg_path env p xs = SOME (T,need) /\ set need SUBSET set fs ==>
  ?A. rp_inspect G env p xs fs = RPWait A
Proof
  simp[frg_path_open] >> strip_tac >>
  gvs[rp_view_def,LET_THM,NULL_EQ,df_missing_empty]
QED

Theorem frg_target_repair:
  rp_check_code G q /\
  frw_walk program 0 oldR newR oldState (q,env) past = FRWMoved ys admitted /\
  frg_path env q ys = SOME (openQ,support) ==>
  (frg_target (batch ++ fs) program oldR oldState past b q target (G,env,newR,flightNeed) =
    frg_success ys (rp_present G env (batch ++ fs) b ys q target newR) <=>
    set (df_missing fs (flightNeed ++ support)) SUBSET set batch)
Proof
  strip_tac >> simp[frg_target_def,LET_THM,NULL_EQ,df_missing_least] >>
  rw[] >> simp[frg_debt_def,frg_success_def]
QED

Theorem frg_target_debt:
  rp_check_code G q /\
  frw_walk program 0 oldR newR oldState (q,env) past = FRWMoved ys admitted /\
  frg_path env q ys = SOME (openQ,support) /\
  df_missing fs (flightNeed ++ support) <> [] ==>
  frg_target fs program oldR oldState past b q target (G,env,newR,flightNeed) =
    frg_debt 1 (df_missing fs (flightNeed ++ support))
Proof simp[frg_target_def,LET_THM,NULL_EQ]
QED

Theorem frg_target_success_iff:
  (frg_target fs program oldR oldState past b q target (H,ws,newR,more) = 40::payload <=>
   ?ys ds flag support.
     rp_check_code H q /\ frw_walk program 0 oldR newR oldState (q,ws) past = FRWMoved ys ds /\
     frg_path ws q ys = SOME (flag,support) /\ set (more ++ support) SUBSET set fs /\
     payload = LENGTH ys :: (ys ++ rp_present H ws fs b ys q target newR))
Proof
  Cases_on `rp_check_code H q` >> simp[frg_target_def] >>
  Cases_on `frw_walk program 0 oldR newR oldState (q,ws) past` >> simp[] >>
  rename1 `frg_path ws q ys` >> Cases_on `frg_path ws q ys` >> simp[] >>
  PairCases_on `x` >> simp[LET_THM,NULL_EQ,df_missing_empty] >>
  rw[] >> simp[frg_success_def,frg_debt_def] >> metis_tac[]
QED

Theorem frg_serve_success_iff:
  (frg_serve hist fs program a past p flight b q target = 40::payload <=>
   ?G env origin r need oldSupport H ws s more ys ds flag support.
     frg_flight flight a = SOME (G,env,origin,r,need) /\ rp_check_code G p /\
     frg_path env p past = SOME (T,oldSupport) /\ set (need ++ oldSupport) SUBSET set hist /\
     frg_flight target b = SOME (H,ws,origin,s,more) /\ rp_check_code H q /\
     frw_walk program 0 r s (p,env) (q,ws) past = FRWMoved ys ds /\
     frg_path ws q ys = SOME (flag,support) /\ set (more ++ support) SUBSET set fs /\
     payload = LENGTH ys :: (ys ++ rp_present H ws fs b ys q target s))
Proof
  Cases_on `frg_flight flight a` >> simp[frg_serve_def] >>
  PairCases_on `x` >> simp[] >>
  Cases_on `rp_check_code x0 p` >> simp[] >>
  Cases_on `frg_path x1 p past` >> simp[] >>
  PairCases_on `x` >> Cases_on `x0'` >> simp[LET_THM,NULL_EQ,df_missing_empty] >>
  IF_CASES_TAC >- (simp[frg_debt_def] >> metis_tac[]) >> gvs[] >>
  Cases_on `frg_flight target b` >> simp[] >> PairCases_on `x` >> simp[] >>
  IF_CASES_TAC >> simp[frg_target_success_iff] >> metis_tac[]
QED

(* When all the old witnesses are still admitted, ask only for new
   requirements, in target manifest order. Current grants can discharge
   some of the new requirements as well. Revocation removes the premise. *)
Theorem frg_retained_witnesses:
  set oldSupport SUBSET set live ==>
  df_missing live targetSupport =
    FILTER (λf. ~MEM f live) (df_missing oldSupport targetSupport)
Proof
  strip_tac >> rewrite_tac[GSYM df_missing_at_repair] >>
  simp[df_missing_def,FILTER_EQ,MEM_nub,SUBSET_DEF] >> metis_tac[SUBSET_DEF]
QED

(* The least additions after retaining exactly the source's required facts
   are measurable even before a custodian finds any new witnesses. *)
Theorem frg_fiber_growth:
  rp_check_code H q /\
  frw_walk program 0 oldR newR oldState (q,ws) past = FRWMoved ys evidence /\
  frg_path ws q ys = SOME (flag,fieldSupport) ==>
  (frg_target (batch ++ oldSupport) program oldR oldState past b q target
     (H,ws,newR,flightSupport) =
     frg_success ys (rp_present H ws (batch ++ oldSupport) b ys q target newR) <=>
   set (df_missing oldSupport (flightSupport ++ fieldSupport)) SUBSET set batch)
Proof metis_tac[frg_target_repair]
QED
