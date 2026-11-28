Theory circleTransportCut
Ancestors
  circleTransport list pair arithmetic

(* The trace contains the ticket after each authored segment. Keeping the
   start ticket separately makes both the initial and final cuts meaningful. *)
Definition ct_tip_def:
  ct_tip input [] = input /\
  ct_tip input (v::rest) = ct_tip v rest
End

Definition ct_trace_def:
  ct_trace law input [] = [] /\
  ct_trace law input (s::rest) =
    let v = ct_act law [s] input in v :: ct_trace law v rest
End

Definition ct_frame_def:
  ct_frame law input path k =
    if k <= LENGTH path then
      SOME (law,input,path,k,ct_trace law input (TAKE k path))
    else NONE
End

Definition ct_verify_def:
  ct_verify (law,input,path,k,trace) <=>
    k <= LENGTH path /\ trace = ct_trace law input (TAKE k path)
End

(* Check the entire incoming audit. Reuse it under the same law, or replay
   the original input and authored prefix in the receiving family. Only the
   remaining segments between k and j run against the resulting tip. *)
Definition ct_move_def:
  ct_move (law,input,path,k,trace) receiving extra j =
    if ct_verify (law,input,path,k,trace) /\ k <= j /\
       j <= LENGTH (path ++ extra) then
      let tape = path ++ extra;
          prior = if receiving = law then trace
                  else ct_trace receiving input (TAKE k path);
          rest = TAKE (j - k) (DROP k tape) in
        SOME (receiving,input,tape,j,
              prior ++ ct_trace receiving (ct_tip input prior) rest)
    else NONE
End

Definition ct_reframe_def:
  ct_reframe frame law j = ct_move frame law [] j
End

Definition ct_advance_def:
  ct_advance (law,input,path,k,trace) j =
    ct_reframe (law,input,path,k,trace) law j
End

Definition ct_reclock_def:
  ct_reclock (law,input,path,k,trace) receiving extra =
    ct_move (law,input,path,k,trace) receiving extra (LENGTH (path ++ extra))
End

Definition ct_continue_def:
  ct_continue (law,input,path,k,trace) extra =
    ct_reclock (law,input,path,k,trace) law extra
End

Theorem ct_trace_length[simp]:
  !path law x. LENGTH (ct_trace law x path) = LENGTH path
Proof
  Induct >> simp[ct_trace_def]
QED

Theorem ct_trace_tip:
  !path law x. ct_tip x (ct_trace law x path) = ct_act law path x
Proof
  Induct >> simp[ct_trace_def,ct_tip_def,ct_act_identity,GSYM ct_act_append]
QED

Theorem ct_trace_append:
  !p q law x. ct_trace law x (p ++ q) =
              ct_trace law x p ++ ct_trace law (ct_act law p x) q
Proof
  Induct >> simp[ct_trace_def,ct_act_identity,GSYM ct_act_append]
QED

Theorem ct_trace_split:
  k <= j ==>
  ct_trace law input (TAKE j tape) =
  ct_trace law input (TAKE k tape) ++
    ct_trace law (ct_act law (TAKE k tape) input) (TAKE (j-k) (DROP k tape))
Proof
  strip_tac >> `j = k + (j-k)` by decide_tac >>
  metis_tac[TAKE_SUM,ct_trace_append]
QED

Theorem ct_trace_at:
  !path law input i. i < LENGTH path ==>
    EL i (ct_trace law input path) = ct_act law (TAKE (SUC i) path) input
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `i` >>
  simp[ct_trace_def,TAKE_def,EL,GSYM ct_act_append]
QED

(* A receiving law can recover the endpoint even when an intermediate ticket
   changes. Exactly the prefixes with zero net winding agree on that row. *)
Theorem ct_reclock_observation_iff:
  i < LENGTH path ==>
    (EL i (ct_trace F input path) = EL i (ct_trace T input path) <=>
     ct_degree (TAKE (SUC i) path) = CPos 0)
Proof
  simp[ct_trace_at,ct_old_grown_equal]
QED

Theorem ct_audit_survives_iff:
  !path input. ct_trace F input path = ct_trace T input path <=>
               EVERY (\s. s = CPos 0) path
Proof
  Induct >> simp[ct_trace_def] >> rpt gen_tac >> Cases_on `h = CPos 0` >>
  gvs[ct_old_grown_equal,ct_degree_def,ct_act_def,ct_neg_def,ct_add_group]
QED

Theorem ct_frame_exact:
  (ct_frame law input path k = SOME frame) <=>
    k <= LENGTH path /\ frame = (law,input,path,k,ct_trace law input (TAKE k path))
Proof
  rw[ct_frame_def] >> metis_tac[]
QED

Theorem ct_verified_iff_captured:
  ct_verify (law,input,path,k,trace) <=>
  ct_frame law input path k = SOME (law,input,path,k,trace)
Proof
  simp[ct_verify_def,ct_frame_exact]
QED

Theorem ct_move_exact:
  ct_move (law,input,path,k,trace) receiving extra j =
    if ct_verify (law,input,path,k,trace) /\ k <= j then
      ct_frame receiving input (path ++ extra) j else NONE
Proof
  rw[ct_move_def,ct_verify_def,ct_frame_def,ct_trace_tip] >>
  `TAKE k (path ++ extra) = TAKE k path` by simp[TAKE_APPEND1] >>
  metis_tac[ct_trace_split]
QED

Theorem ct_move_composes:
  ct_move (law,input,path,k,trace) middle e j = SOME mid /\
  j <= n /\ n <= LENGTH (path ++ e ++ f) ==>
  ct_move mid receiving f n = ct_move (law,input,path,k,trace) receiving (e ++ f) n
Proof
  rw[ct_move_exact,ct_frame_def] >> gvs[ct_move_exact,ct_verify_def,ct_frame_def] >>
  simp[APPEND_ASSOC]
QED

Theorem ct_reclock_composes:
  ct_reclock (law,input,path,k,trace) middle e = SOME mid ==>
  ct_reclock mid receiving f = ct_reclock (law,input,path,k,trace) receiving (e ++ f)
Proof
  rw[ct_reclock_def,ct_move_exact,ct_frame_def] >>
  simp[ct_reclock_def,ct_move_exact,ct_verify_def,ct_frame_def,APPEND_ASSOC] >>
  metis_tac[TAKE_LENGTH_ID_rwt,LENGTH_APPEND,ADD_COMM]
QED

Theorem ct_recut_composes:
  ct_reframe (law,input,path,k,trace) middle j = SOME mid /\ j <= n /\ n <= LENGTH path ==>
  ct_reframe mid receiving n = ct_reframe (law,input,path,k,trace) receiving n
Proof
  rw[ct_reframe_def,ct_move_exact,ct_frame_def] >>
  gvs[ct_move_exact,ct_frame_def,ct_verify_def]
QED

Theorem ct_cancelled_trace_observable:
  let p = [CPos 1; CNeg 0]; q = [CPos 0; CPos 0]; x = CPos 0 in
    ct_degree p = ct_degree q /\
    ct_act F p x = ct_act F q x /\
    ct_trace F x p = [CPos 1; CPos 0] /\
    ct_trace F x q = [CPos 0; CPos 0]
Proof
  EVAL_TAC
QED
