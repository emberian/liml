Theory clockProofChartWire
Ancestors clockProofChart clockProofTransformer clockProofDegree circleTransportClaim circleTransport arithmetic list option pair

Definition cpc_words_def:
  cpc_words (CPCLinear p) = 0::LENGTH (cpt_words p)::cpt_words p /\
  cpc_words (CPCSet s) = [1;cpt_zig s] /\
  cpc_words (CPCAt n a b) = 2::n::(cpc_words a ++ cpc_words b) /\
  cpc_words (CPCCompose a b) = 3::(cpc_words a ++ cpc_words b)
End

Definition cpc_prefix_def:
  cpc_prefix read [] = NONE /\ cpc_prefix read (n::ws) =
    if n <= LENGTH ws then
      (case read (TAKE n ws) of NONE => NONE | SOME p => SOME (p,DROP n ws))
    else NONE
End

Definition cpc_pair_def:
  cpc_pair build next ws =
    case next ws of NONE => NONE | SOME (a,more) =>
      case next more of NONE => NONE | SOME (b,rest) => SOME (build a b,rest)
End

(* Fuel bounds recursion depth. Linear leaves read an exactly delimited
   source program, leaving the next chart untouched. *)
Definition cpc_parse_def:
  cpc_parse 0 ws = NONE /\ cpc_parse (SUC fuel) [] = NONE /\
  cpc_parse (SUC fuel) (tag::args) =
    if tag = 0 then
      (case cpc_prefix cpt_read args of NONE => NONE | SOME (p,rest) => SOME (CPCLinear p,rest))
    else if tag = 1 then
      (case args of [] => NONE | z::rest => SOME (CPCSet (cpt_unzig z),rest))
    else if tag = 2 then
      (case args of [] => NONE | n::rest => cpc_pair (CPCAt n) (cpc_parse fuel) rest)
    else if tag = 3 then cpc_pair CPCCompose (cpc_parse fuel) args
    else NONE
End

Definition cpc_read_def:
  cpc_read ws = case cpc_parse (LENGTH ws) ws of SOME (c,[]) => SOME c | _ => NONE
End

Definition cpc_frame_def:
  cpc_frame ws = case cpc_prefix cpc_read ws of
    SOME (p,k::rest) => SOME ((p,cpt_unzig k),rest) | _ => NONE
End

Definition cpc_put_def:
  cpc_put p k = LENGTH (cpc_words p) :: (cpc_words p ++ [cpt_zig k])
End

Definition cpc_compare_def:
  cpc_compare a k b l =
    let x = cpc_apply a k; y = cpc_apply b l in
      [4n;cpt_zig x;cpt_zig y;if x=y then 1 else 0;if cpt_parity x=cpt_parity y then 1 else 0]
End

(* The exact case has the same signed encoding as the ground checker.
   Positive moduli use Euclidean residue, including on negative windings. *)
Definition cpc_key_def:
  cpc_key m z =
    if m = 0 then cpt_zig z else
    case z of CPos w => w MOD m | CNeg w =>
      let r = SUC w MOD m in if r = 0 then 0 else m-r
End

Definition cpc_descent_def:
  cpc_descent p m n =
    let a = cpc_key n (cpt_apply p (CPos 0));
        b = cpc_key n (cpt_apply p (CPos m))
    in [5n;cpt_zig (cpt_degree p);if a=b then 1 else 0;
        0;cpt_zig (CPos m);cpc_key m (CPos 0);cpc_key m (CPos m);a;b]
End

Definition cpc_execute_def:
  cpc_execute [] = cpt_execute [] /\ cpc_execute (opn::args) =
    if opn = 2 then
      (case cpc_frame args of SOME ((c,k),[]) => [3;cpt_zig (cpc_apply c k)] | _ => [0])
    else if opn = 3 then
      (case cpc_frame args of NONE => [0] | SOME ((a,k),more) =>
         case cpc_frame more of SOME ((b,l),[]) => cpc_compare a k b l | _ => [0])
    else if opn = 4 then
      (case cpc_prefix cpt_read args of SOME (p,[m;n]) => cpc_descent p m n | _ => [0])
    else cpt_execute (opn::args)
End
