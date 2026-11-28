Theory clockProofChartEquality
Ancestors clockProofChartWire clockProofChart clockProofDegree circleTransport arithmetic list

(* A nonzero integral slope never shrinks positive magnitude below its
   input. A constant inner chart sends the whole remaining tail to one
   fixed input of the outer chart. *)
Definition cpe_cut_def:
  cpe_cut (CPCLinear p) = 0 /\ cpe_cut (CPCSet z) = 0 /\
  cpe_cut (CPCAt n yes no) = MAX n (cpe_cut no) /\
  cpe_cut (CPCCompose f g) = MAX (cpe_cut f) (cpe_cut g)
End

Definition cpe_search_def:
  cpe_search a b 0 start = NONE /\
  cpe_search a b (SUC fuel) start =
    let x = cpc_apply a (CPos start); y = cpc_apply b (CPos start) in
      if x=y then cpe_search a b fuel (SUC start) else SOME (start,x,y)
End

Definition cpe_check_def:
  cpe_check a b =
    case cpe_search a b (MAX (cpe_cut a) (cpe_cut b) + 2) 1 of
      NONE => [6n;1] | SOME (n,x,y) => [6;0;n;cpt_zig x;cpt_zig y]
End

Definition cpe_execute_def:
  cpe_execute [] = cpc_execute [] /\ cpe_execute (opn::args) =
    if opn = 5 then
      (case cpc_prefix cpc_read args of NONE => [0] | SOME (a,more) =>
         case cpc_prefix cpc_read more of SOME (b,[]) => cpe_check a b | _ => [0])
    else cpc_execute (opn::args)
End
