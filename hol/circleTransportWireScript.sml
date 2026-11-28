Theory circleTransportWire
Ancestors
  circleTransport circleTransportCodec circleTransportCut circleTransportClaim
  list option pair arithmetic

Type ctw_frame = ``:bool # ct_int # ct_int list # num # ct_int list``

Datatype:
  ct_request =
    CTWDegree (ct_int list)
  | CTWJoin (ct_int list # ct_int list)
  | CTWInverse (ct_int list)
  | CTWApply (bool # ct_int # ct_int list)
  | CTWSuspend (bool # ct_int # ct_int list # num)
  | CTWAdvance (ctw_frame # num)
  | CTWClaim (ctw_frame # bool # num # num list)
  | CTWReframe (ctw_frame # bool # num)
  | CTWReclock (ctw_frame # bool # ct_int list)
  | CTWVerify ctw_frame
End

Definition ctw_put_num_def:
  ctw_put_num (n:num) = [n]
End

Definition ctw_num_def:
  ctw_num ([]:num list) = NONE /\
  ctw_num (n::ns) = SOME (n,ns)
End

Definition ctw_put_law_def:
  ctw_put_law b = [if b then 1n else 0]
End

Definition ctw_law_def:
  ctw_law ([]:num list) = NONE /\
  ctw_law (n::ns) = if n = 0 then SOME (F,ns)
                     else if n = 1 then SOME (T,ns) else NONE
End

Definition ctw_put_nums_def:
  ctw_put_nums (ns:num list) = LENGTH ns::ns
End

Definition ctw_nums_def:
  ctw_nums ([]:num list) = NONE /\
  ctw_nums (n::ns) =
    if n <= LENGTH ns then SOME (TAKE n ns,DROP n ns) else NONE
End

(* Parsers return an unconsumed suffix. Only the outer request parser
   requires EOF; a frame can occur before receiving-law or cut arguments. *)
Definition ctw_cat_def:
  ctw_cat (l:'a -> num list) (r:'b -> num list) (x,y) = l x ++ r y
End

Definition ctw_pair_def:
  ctw_pair l r xs =
    case l xs of
      NONE => NONE
    | SOME (x,ys) =>
        case r ys of
          NONE => NONE
        | SOME (y,zs) => SOME ((x,y),zs)
End

Definition ctw_finish_def:
  ctw_finish ctor parse xs =
    case parse xs of
      NONE => NONE
    | SOME (x,rest) => if NULL rest then SOME (ctor x) else NONE
End

Definition ctw_put_frame_def:
  ctw_put_frame f = ctw_cat ctw_put_law
    (ctw_cat ct_put_int (ctw_cat ct_put_path (ctw_cat ctw_put_num ct_put_path))) f
End

Definition ctw_get_frame_def:
  ctw_get_frame xs = ctw_pair ctw_law
    (ctw_pair ct_get_int (ctw_pair ct_get_path (ctw_pair ctw_num ct_get_path))) xs
End

Definition ctw_read_def:
  ctw_read (opn:num) xs =
    if opn = 0 then ctw_finish CTWDegree ct_get_path xs
    else if opn = 1 then ctw_finish CTWJoin (ctw_pair ct_get_path ct_get_path) xs
    else if opn = 2 then ctw_finish CTWInverse ct_get_path xs
    else if opn = 3 then ctw_finish CTWApply
      (ctw_pair ctw_law (ctw_pair ct_get_int ct_get_path)) xs
    else if opn = 4 then ctw_finish CTWSuspend
      (ctw_pair ctw_law (ctw_pair ct_get_int (ctw_pair ct_get_path ctw_num))) xs
    else if opn = 5 then ctw_finish CTWAdvance (ctw_pair ctw_get_frame ctw_num) xs
    else if opn = 6 then ctw_finish CTWClaim
      (ctw_pair ctw_get_frame (ctw_pair ctw_law (ctw_pair ctw_num ctw_nums))) xs
    else if opn = 7 then ctw_finish CTWReframe
      (ctw_pair ctw_get_frame (ctw_pair ctw_law ctw_num)) xs
    else if opn = 8 then ctw_finish CTWReclock
      (ctw_pair ctw_get_frame (ctw_pair ctw_law ct_get_path)) xs
    else if opn = 9 then ctw_finish CTWVerify ctw_get_frame xs
    else NONE
End

Definition ctw_parse_def:
  ctw_parse [] = NONE /\
  ctw_parse [a] = NONE /\
  ctw_parse [a;b] = NONE /\
  ctw_parse (a::b::tag::xs) =
    if a = 41 /\ b = 1 then ctw_read tag xs else NONE
End

Definition ctw_encode_def:
  ctw_encode (CTWDegree x) = [41;1;0] ++ ct_put_path x /\
  ctw_encode (CTWJoin x) = [41;1;1] ++ ctw_cat ct_put_path ct_put_path x /\
  ctw_encode (CTWInverse x) = [41;1;2] ++ ct_put_path x /\
  ctw_encode (CTWApply x) = [41;1;3] ++
    ctw_cat ctw_put_law (ctw_cat ct_put_int ct_put_path) x /\
  ctw_encode (CTWSuspend x) = [41;1;4] ++
    ctw_cat ctw_put_law (ctw_cat ct_put_int (ctw_cat ct_put_path ctw_put_num)) x /\
  ctw_encode (CTWAdvance x) = [41;1;5] ++ ctw_cat ctw_put_frame ctw_put_num x /\
  ctw_encode (CTWClaim x) = [41;1;6] ++
    ctw_cat ctw_put_frame (ctw_cat ctw_put_law (ctw_cat ctw_put_num ctw_put_nums)) x /\
  ctw_encode (CTWReframe x) = [41;1;7] ++
    ctw_cat ctw_put_frame (ctw_cat ctw_put_law ctw_put_num) x /\
  ctw_encode (CTWReclock x) = [41;1;8] ++
    ctw_cat ctw_put_frame (ctw_cat ctw_put_law ct_put_path) x /\
  ctw_encode (CTWVerify x) = [41;1;9] ++ ctw_put_frame x
End

Definition ctw_result_frame_def:
  ctw_result_frame result =
    case result of NONE => [0n] | SOME f => 1::ctw_put_frame f
End

Definition ctw_claim_def:
  ctw_claim (law,input,path,k,trace) receiving modulus cuts =
    if ct_verify (law,input,path,k,trace) /\ EVERY (\i. i <= k) cuts then
      1n :: ctw_put_nums (ct_claim_losses law receiving input path cuts modulus)
    else [0]
End

Definition ctw_run_def:
  ctw_run (CTWDegree p) = 1n :: ct_put_int (ct_degree p) /\
  ctw_run (CTWJoin (p,q)) = 1 :: ct_put_path (p ++ q) /\
  ctw_run (CTWInverse p) = 1 :: ct_put_path (ct_reverse p) /\
  ctw_run (CTWApply (law,z,p)) = 1 :: ct_put_int (ct_act law p z) /\
  ctw_run (CTWSuspend (law,z,p,k)) = ctw_result_frame (ct_frame law z p k) /\
  ctw_run (CTWAdvance (f,k)) = ctw_result_frame (ct_advance f k) /\
  ctw_run (CTWClaim (f,law,m,ii)) = ctw_claim f law m ii /\
  ctw_run (CTWReframe (f,law,k)) = ctw_result_frame (ct_reframe f law k) /\
  ctw_run (CTWReclock (f,law,p)) = ctw_result_frame (ct_reclock f law p) /\
  ctw_run (CTWVerify f) = (if ct_verify f then [1] else [0])
End

Definition ct_wire_def:
  ct_wire xs = if xs = [41;1] then [1;41;1] else
               case ctw_parse xs of NONE => [2] | SOME req => ctw_run req
End

Theorem ctw_handshake[simp]:
  ct_wire [41;1] = [1;41;1]
Proof simp[ct_wire_def]
QED

Theorem ctw_reject_undecoded:
  xs <> [41;1] /\ ctw_parse xs = NONE ==> ct_wire xs = [2]
Proof simp[ct_wire_def]
QED
