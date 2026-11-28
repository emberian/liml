Theory clockProofTransformer
Ancestors clockProofDegree circleTransport arithmetic list option pair

Definition cpt_words_def:
  cpt_words CPTIncoming = [0n] /\ cpt_words CPTStay = [1] /\
  cpt_words (CPTReverse p) = 2::cpt_words p /\
  cpt_words (CPTThen p q) = 3::(cpt_words p ++ cpt_words q)
End

(* Consume the prefix notation right-to-left. Each pending child on the
   stack is already a complete checked subtree. *)
Definition cpt_step_def:
  cpt_step (tag:num) stack =
    if tag = 0 then SOME (CPTIncoming::stack)
    else if tag = 1 then SOME (CPTStay::stack)
    else if tag = 2 then
      (case stack of [] => NONE | p::ps => SOME (CPTReverse p::ps))
    else if tag = 3 then
      (case stack of p::q::ps => SOME (CPTThen p q::ps) | _ => NONE)
    else NONE
End

Definition cpt_scan_def:
  cpt_scan [] = SOME [] /\ cpt_scan (t::ts) =
    case cpt_scan ts of NONE => NONE | SOME stack => cpt_step t stack
End

Definition cpt_read_def:
  cpt_read words = case cpt_scan words of SOME [p] => SOME p | _ => NONE
End

Definition cpt_flat_def:
  cpt_flat [] = [] /\ cpt_flat (p::ps) = cpt_words p ++ cpt_flat ps
End

Definition cpt_frame_def:
  cpt_frame [] = NONE /\
  cpt_frame (n::ws) =
    if n < LENGTH ws then
      (case (cpt_read (TAKE n ws), DROP n ws) of
       (SOME p,k::rest) => SOME ((p,cpt_unzig k),rest) | _ => NONE)
    else NONE
End

Definition cpt_put_def:
  cpt_put p k = LENGTH (cpt_words p) :: (cpt_words p ++ [cpt_zig k])
End

Definition cpt_run_def:
  cpt_run p k = [1n; cpt_zig (cpt_degree p); cpt_zig (cpt_apply p k)]
End

Definition cpt_compare_def:
  cpt_compare p k q l =
    let x = cpt_apply p k; y = cpt_apply q l in
      [2n; cpt_zig x; cpt_zig y; if x=y then 1 else 0;
       if cpt_parity x=cpt_parity y then 1 else 0]
End

(* The bare zero packet is the standard persistent worker preflight.
   Every executable packet exhausts its declared source and outer frame. *)
Definition cpt_execute_def:
  cpt_execute ws =
    if ws = [0n] then [42n;1] else
    case ws of [] => [0] | opn::args =>
    case cpt_frame args of NONE => [0] | SOME ((p,k),more) =>
      if opn = 0 /\ NULL more then cpt_run p k
      else if opn = 1 then
        (case cpt_frame more of SOME ((q,l),[]) => cpt_compare p k q l | _ => [0])
      else [0]
End
