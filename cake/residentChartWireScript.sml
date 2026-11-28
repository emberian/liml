Theory residentChartWire
Ancestors
  residentChartCallWords residentChartWords dependentFrameWire dependentFrameWords
  list pair option

Definition dc_image_def:
  dc_image scope domain channels history archive =
    1n :: (dc_chart_words scope domain channels history ++ archive)
End

Definition dc_seal_packet_def:
  dc_seal_packet fs scope domain channels history archive =
    dc_seal_data fs (dc_image scope domain channels history archive)
End

Theorem dc_image_unique:
  dc_image scope domain channels history archive =
  dc_image scope' domain' channels' history' archive' <=>
  (scope,domain,channels,history,archive) =
  (scope',domain',channels',history',archive')
Proof
  simp[dc_image_def] >> eq_tac
  >- (disch_then (mp_tac o AP_TERM ``dc_read_chart``) >> simp[]) >>
  rw[]
QED

(* An issued operation-29 frame reserves the reply slot for the receiver.
   The tape contains the normalization prefix followed by the six sent
   offer words. The issuing guard rechecks their values at seal time. *)
Definition dc_read_issued_def:
  dc_read_issued archive =
    case df_parse_frame archive of NONE => NONE |
      SOME (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,a,B) =>
        if a = 0 /\ LENGTH wit = n + 6 then
          SOME (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B)
        else NONE
End

Definition dc_read_image_def:
  dc_read_image [] = NONE /\
  dc_read_image (version::ws) =
    if version = 1n then
      case dc_read_chart ws of NONE => NONE | SOME (chart,archive) =>
      case dc_read_issued archive of NONE => NONE | SOME frame => SOME (chart,frame)
    else NONE
End

Definition dc_wire_with_def:
  dc_wire_with serve ws =
    case dc_read_call ws of NONE => [2n] | SOME (action,obs,fs,image) =>
    case dc_read_image image of NONE => [2] |
      SOME ((scope,domain,channels,history),
            (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B)) =>
        serve action image scope domain channels history obs fs
          n wit m sel old fresh ds ss vs s pre post l r w B
End

Theorem dc_read_issued_exact:
  dc_read_issued archive = SOME (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B) <=>
  m <= 2 /\ LENGTH wit = n + 6 /\
  archive = df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B
Proof
  simp[dc_read_issued_def,AllCaseEqs(),df_parse_frame_exact] >> metis_tac[]
QED

Theorem dc_read_image_exact:
  dc_read_image image = SOME ((scope,domain,channels,history),
        (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B)) <=>
  m <= 2 /\ LENGTH wit = n + 6 /\
  image = dc_image scope domain channels history
    (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)
Proof
  Cases_on `image` >> simp[dc_image_def,dc_read_image_def,AllCaseEqs(),
                            dc_read_chart_exact,dc_read_issued_exact] >>
  metis_tac[]
QED

Theorem dc_image_roundtrip[simp]:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  dc_read_image (dc_image scope domain channels history
    (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)) =
    SOME ((scope,domain,channels,history),
          (n,wit,m,sel,old,fresh,ds,ss,vs,s,pre,post,l,r,w,B))
Proof simp[dc_read_image_exact]
QED

Theorem dc_wire_seal:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let archive = df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B in
  dc_wire_with serve (dc_seal_packet fs scope domain channels history archive) =
  serve 0 (dc_image scope domain channels history archive) scope domain channels history
    [] fs n wit m sel old fresh ds ss vs s pre post l r w B
Proof simp[dc_wire_with_def,dc_seal_packet_def,LET_THM]
QED

Theorem dc_wire_return:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let image = dc_image scope domain channels history
                (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) in
  dc_wire_with serve (dc_return_packet obs fs image) =
  serve 1 image scope domain channels history obs fs
    n wit m sel old fresh ds ss vs s pre post l r w B
Proof simp[dc_wire_with_def,LET_THM]
QED

(* Every result beyond a decoding refusal comes from exactly the chart and
   issued-frame syntax in these bytes. Return has no second source slot. *)
Theorem dc_wire_exact:
  out <> [2] ==>
  (dc_wire_with serve ws = out <=>
   ?action obs fs image scope domain channels history
    n wit m sel old fresh ds ss vs s pre post l r w B.
     ((action = 0 /\ obs = [] /\ ws = dc_seal_data fs image) \/
      (action = 1 /\ ws = dc_return_packet obs fs image)) /\
     m <= 2 /\ LENGTH wit = n + 6 /\
     image = dc_image scope domain channels history
       (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B) /\
     serve action image scope domain channels history obs fs
       n wit m sel old fresh ds ss vs s pre post l r w B = out)
Proof
  strip_tac >> reverse eq_tac >- (rpt strip_tac >> gvs[dc_wire_with_def]) >>
  Cases_on `dc_read_call ws` >- simp[dc_wire_with_def] >>
  PairCases_on `x` >> Cases_on `dc_read_image x3` >- simp[dc_wire_with_def] >>
  PairCases_on `x` >> simp[dc_wire_with_def] >> strip_tac >>
  fs[dc_read_call_exact,dc_read_image_exact] >> gvs[] >> metis_tac[]
QED
