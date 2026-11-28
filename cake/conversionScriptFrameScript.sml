Theory conversionScriptFrame
Ancestors
  dependentFlightWire dependentFlightWords dependentFrameService dependentFrameWire
  dependentFrameWords requestGrowthCanonical requestGrowthWire calculusWire
  natFrames openImage list pair sum option arithmetic

(* The script instruction supplies a typed action. Its word representation
   contains no authority table: the only such table is the receiving vat's. *)
Datatype:
  csw_operation =
    CSWCapture num | CSWReopen | CSWIssue | CSWReturn num
  | CSWGrow bool num num (num list) ((num # bool list # rc_term) list)
            ((num # num) list)
End

Definition csw_parse_growth_def:
  csw_parse_growth flight (m::sel::nf::nd::ns::ws) =
    (if 2 < m then NONE else
     case take_fields nf ws of NONE => NONE | SOME (fresh,r1) =>
     case rg_read_rows nd r1 of NONE => NONE | SOME (donors,r2) =>
     case take_pairs ns r2 of SOME (seams,[]) => SOME (CSWGrow flight m sel fresh donors seams)
                            | _ => NONE) /\
  csw_parse_growth flight _ = NONE
End

Definition csw_decode_op_def:
  csw_decode_op [] = NONE /\
  csw_decode_op (kind::ws) =
    if kind = 0n then (case ws of [n] => SOME (CSWCapture n) | _ => NONE)
    else if kind = 1 then (if NULL ws then SOME CSWReopen else NONE)
    else if kind = 2 then (if NULL ws then SOME CSWIssue else NONE)
    else if kind = 3 then (case ws of [a] => SOME (CSWReturn a) | _ => NONE)
    else if kind = 4 \/ kind = 5 then csw_parse_growth (kind = 5) ws
    else NONE
End

Definition csw_valid_action_def:
  csw_valid_action words = IS_SOME (csw_decode_op words)
End

Definition csw_encode_op_def:
  csw_encode_op (CSWCapture n) = [0;n] /\
  csw_encode_op CSWReopen = [1] /\
  csw_encode_op CSWIssue = [2] /\
  csw_encode_op (CSWReturn a) = [3;a] /\
  csw_encode_op (CSWGrow flight m sel fresh donors seams) =
    (if flight then 5 else 4)::m::sel::LENGTH fresh::LENGTH donors::LENGTH seams::
      (fresh ++ rg_write_rows donors ++ pack_pairs seams)
End

(* A script may inspect every public word of the selected result. Open frames
   have no result yet. For an issued frame, index one starts the actual offer. *)
Definition csw_fields_def:
  csw_fields [] = NONE /\
  csw_fields (mark::body) =
    if mark = 1n then
      (if NULL body \/ LENGTH body = 9 then SOME (mark::body) else NONE)
    else if mark = 8 then
      (case df_parse_frame (0::0::body) of NONE => NONE | SOME _ => SOME [])
    else if mark = 5 \/ mark = 7 then
      (case df_parse_frame body of NONE => NONE
       | SOME (n,wit,m,sel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) =>
         if n = 0 then NONE else
         if mark = 5 then (if LENGTH wit = n then SOME (5::wit) else NONE)
         else if LENGTH wit = n + 6 /\ a = 0 then SOME (7::DROP n wit) else NONE)
    else NONE
End

Definition csw_valid_frame_def:
  csw_valid_frame image = IS_SOME (csw_fields image)
End

Definition csw_read_def:
  csw_read image ix = case csw_fields image of NONE => NONE | SOME ws => oi_fetch ws ix
End

(* Parse the complete open request before inserting fresh facts. An archived
   fact field must be empty even when it happens to equal the receiving cut. *)
Definition csw_capture_route_def:
  csw_capture_route fs n body =
    case df_parse_frame (0::0::body) of NONE => NONE
    | SOME (_,_,m,sel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) =>
      SOME (F,df_capture_packet n m sel old fresh donors seams fs vs s pre post l r w a B)
End

Definition csw_typed_route_def:
  csw_typed_route fs mark body (CSWCapture n) =
    (if mark = 8n then csw_capture_route fs n body else NONE) /\
  csw_typed_route fs mark body CSWReopen =
    (if mark = 5 then SOME (F,df_reopen_packet fs body) else NONE) /\
  csw_typed_route fs mark body CSWIssue =
    (if mark = 5 then SOME (T,df_issue_packet fs body) else NONE) /\
  csw_typed_route fs mark body (CSWReturn a) =
    (if mark = 7 then SOME (T,df_return_packet a fs body) else NONE) /\
  csw_typed_route fs mark body (CSWGrow flight m sel fresh donors seams) =
    (if mark <> 5 then NONE else if flight then
       SOME (T,df_issue_growth_packet m sel fresh donors seams fs body)
     else SOME (F,df_grow_packet m sel fresh donors seams fs body))
End

Definition csw_route_def:
  csw_route fs [] op = NONE /\
  csw_route fs (mark::body) op =
    if ~csw_valid_frame (mark::body) then NONE else
    case csw_decode_op op of NONE => NONE
    | SOME action => csw_typed_route fs mark body action
End

Definition csw_classify_def:
  csw_classify ([]:num list) = INL [] /\
  csw_classify (tag::rest) =
    if tag = 1 \/ tag = 5 \/ tag = 7 then
      (if csw_valid_frame (tag::rest) then INR (tag::rest) else INL [2])
    else INL (tag::rest)
End

Definition csw_act_def:
  csw_act fs (live:num list) origin op =
    case csw_route fs origin op of NONE => INL [2n]
    | SOME (flight,packet) =>
      csw_classify (if flight then df_flight_with df_serve packet
                    else df_wire_with df_serve packet)
End

Theorem csw_act_route:
  csw_route fs origin op = SOME (flight,packet) ==>
  csw_act fs live origin op =
    csw_classify (if flight then df_flight_with df_serve packet
                  else df_wire_with df_serve packet)
Proof simp[csw_act_def]
QED

Theorem csw_act_no_route:
  csw_route fs origin op = NONE ==> csw_act fs live origin op = INL [2]
Proof simp[csw_act_def]
QED

Theorem csw_receiver_cut:
  csw_act fs live origin op = csw_act fs changed origin op
Proof simp[csw_act_def]
QED

Definition csw_operation_ok_def:
  csw_operation_ok (CSWGrow flight m sel more rows joins) = (m <= 2) /\
  csw_operation_ok _ = T
End

Triviality pairs_empty[simp]:
  take_pairs (LENGTH joins) (pack_pairs joins) = SOME (joins,[])
Proof metis_tac[take_pairs_pack,APPEND_NIL]
QED

Theorem csw_decode_encode[simp]:
  csw_operation_ok action ==>
  csw_decode_op (csw_encode_op action) = SOME action
Proof
  Cases_on `action` >>
  rw[csw_operation_ok_def,csw_encode_op_def,csw_decode_op_def,csw_parse_growth_def,
     GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",take_fields_append,take_pairs_pack]
QED

Triviality csw_growth_sound:
  !flight ws action. csw_parse_growth flight ws = SOME action ==>
    csw_operation_ok action /\ csw_encode_op action = (if flight then 5 else 4)::ws
Proof
  ho_match_mp_tac csw_parse_growth_ind >>
  simp[csw_parse_growth_def,AllCaseEqs()] >> rw[] >>
  imp_res_tac take_fields_sound >> imp_res_tac take_pairs_sound >>
  gvs[rg_read_rows_exact,csw_operation_ok_def,csw_encode_op_def]
QED

Theorem csw_decode_sound:
  csw_decode_op ws = SOME action ==>
  csw_operation_ok action /\ ws = csw_encode_op action
Proof
  Cases_on `ws` >> simp[csw_decode_op_def] >> rw[] >>
  gvs[AllCaseEqs(),NULL_EQ,csw_encode_op_def,csw_operation_ok_def] >>
  imp_res_tac csw_growth_sound >> gvs[]
QED

Theorem csw_decode_exact:
  csw_decode_op ws = SOME action <=>
  csw_operation_ok action /\ ws = csw_encode_op action
Proof metis_tac[csw_decode_sound,csw_decode_encode]
QED

Theorem csw_open_fields[simp]:
  m <= 2 ==>
  csw_fields (8::rg_packet m i old fresh ds ss [] vs s pre post l r w a B) = SOME []
Proof simp[csw_fields_def,df_parse_frame_def,take_fields_def]
QED

Theorem csw_open_authority_rejected:
  m <= 2 /\ oldfs <> [] ==>
  ~csw_valid_frame (8::rg_packet m i old fresh ds ss oldfs vs s pre post l r w a B)
Proof Cases_on `oldfs` >> simp[csw_valid_frame_def,csw_fields_def,df_parse_frame_def,take_fields_def]
QED

Theorem csw_capture_fields[simp]:
  m <= 2 /\ n <> 0 /\ LENGTH wit = n ==>
  csw_fields (5::df_frame n wit m i old fresh ds ss vs s pre post l r w a B) = SOME (5::wit)
Proof simp[csw_fields_def]
QED

Theorem csw_issued_fields[simp]:
  m <= 2 /\ n <> 0 /\ LENGTH wit = n + 6 ==>
  csw_fields (7::df_frame n wit m i old fresh ds ss vs s pre post l r w 0 B) = SOME (7::DROP n wit)
Proof simp[csw_fields_def]
QED

Theorem csw_capture:
  m <= 2 ==>
  csw_act fs live (8::rg_packet m i old fresh ds ss [] vs s pre post l r w a B) [0;n] =
    csw_classify (df_serve 0 n [] m i old fresh ds ss fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_decode_op_def,csw_typed_route_def,
       csw_capture_route_def,df_parse_frame_def,take_fields_def,df_wire_capture]
QED

Theorem csw_reopen:
  m <= 2 /\ n <> 0 /\ LENGTH wit = n ==>
  csw_act fs live (5::df_frame n wit m i old fresh ds ss vs s pre post l r w a B) [1] =
    csw_classify (df_serve 1 n wit m i old fresh ds ss fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_decode_op_def,csw_typed_route_def,
       df_wire_reopen]
QED

Theorem csw_issue:
  m <= 2 /\ n <> 0 /\ LENGTH wit = n ==>
  csw_act fs live (5::df_frame n wit m i old fresh ds ss vs s pre post l r w a B) [2] =
    csw_classify (df_serve 2 n wit m i old fresh ds ss fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_decode_op_def,csw_typed_route_def,
       df_flight_issue_packet]
QED

Theorem csw_return:
  m <= 2 /\ n <> 0 /\ LENGTH wit = n + 6 ==>
  csw_act fs live (7::df_frame n wit m i old fresh ds ss vs s pre post l r w 0 B) [3;a] =
    csw_classify (df_serve 3 n wit m i old fresh ds ss fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_decode_op_def,csw_typed_route_def,
       df_flight_return_packet]
QED

Theorem csw_growth_issue:
  m <= 2 /\ q <= 2 /\ n <> 0 /\ LENGTH wit = n ==>
  csw_act fs live (5::df_frame n wit q i old fresh ds ss vs s pre post l r w a B)
    (csw_encode_op (CSWGrow T m j more rows joins)) =
    csw_classify (df_serve 2 n wit m j old (fresh ++ more) (ds ++ rows) (ss ++ joins)
                           fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_typed_route_def,
       csw_operation_ok_def,df_flight_issue_growth_packet]
QED

Theorem csw_growth_reopen:
  m <= 2 /\ q <= 2 /\ n <> 0 /\ LENGTH wit = n ==>
  csw_act fs live (5::df_frame n wit q i old fresh ds ss vs s pre post l r w a B)
    (csw_encode_op (CSWGrow F m j more rows joins)) =
    csw_classify (df_serve 1 n wit m j old (fresh ++ more) (ds ++ rows) (ss ++ joins)
                           fs vs s pre post l r w a B)
Proof
  simp[csw_act_def,csw_route_def,csw_valid_frame_def,csw_typed_route_def,
       csw_operation_ok_def,df_wire_grow]
QED

Theorem csw_classify_valid_next:
  !out next. csw_classify out = INR next ==> csw_valid_frame next
Proof Cases >> rw[csw_classify_def] >> gvs[]
QED

Theorem csw_act_valid_next:
  csw_act fs live origin op = INR next ==> csw_valid_frame next
Proof
  rw[csw_act_def, AllCaseEqs()] >> metis_tac[csw_classify_valid_next]
QED

Theorem csw_act_valid_op:
  csw_act fs live origin op = INR next ==> csw_valid_action op
Proof
  Cases_on `origin` >> rw[csw_act_def,csw_route_def,csw_valid_action_def,AllCaseEqs()] >>
  BasicProvers.every_case_tac >> gvs[]
QED
