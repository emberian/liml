Theory interactionNetExecution
Ancestors interactionNet std_prelude ml_translator exportEncoding list
Libs preamble ml_translatorLib

(* The first five words after `present` identify the registered route. The
   next five identify the envelope. Zero encodes no previous cursor, and
   SUC i encodes i. No wire word grants authority: the caller must obtain
   the allow bit from its own current policy. *)
Definition inet_wire_def:
  inet_wire (xs:num list) =
    case xs of
      [0] => [17;1]
    | [1; present; p;s;k;e;b; p';s';k';e';b'; permit;prior;n;act] =>
        if present <= 1 /\ permit <= 1 /\ act <= 1 then
          [iplan (if present = 1 then SOME (IRoute p s k e b) else NONE)
                 (IRoute p' s' k' e' b') (permit = 1)
                 (if prior = 0 then NONE else SOME (prior-1)) n (act = 1)]
        else []
    | _ => []
End

Theorem inet_connected_wire:
  inet_wire [1;1;p;s;k;e;b; p';s';k';e';b'; if allow then 1 else 0;
             case prior of NONE => 0 | SOME i => SUC i; n; if act then 1 else 0] =
  [iplan (SOME (IRoute p s k e b)) (IRoute p' s' k' e' b') allow prior n act]
Proof
  Cases_on `prior` >> Cases_on `allow` >> Cases_on `act` >> simp[inet_wire_def]
QED

Theorem inet_disconnected_wire:
  inet_wire [1;0;p;s;k;e;b; p';s';k';e';b'; if allow then 1 else 0; prior; n;
             if act then 1 else 0] = [0]
Proof
  Cases_on `allow` >> Cases_on `act` >> simp[inet_wire_def,iplan_def]
QED

val _ = translation_extends "std_prelude";
val _ = use_full_type_names := false;
val _ = translate iplan_def;
val wire_cert = translate inet_wire_def;
val _ = if null (hyp wire_cert) andalso aconv (concl wire_cert)
             “(LIST_TYPE NUM --> LIST_TYPE NUM) inet_wire inet_wire_v” then ()
        else raise Fail "routing closure acquired a precondition";
Theorem inet_wire_returns:
  AppReturns (LIST_TYPE NUM input) inet_wire_v (LIST_TYPE NUM (inet_wire input))
Proof
  simp[BETA_RULE (REWRITE_RULE [Arrow_def] wire_cert)]
QED

val kernel_state = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
val kernel_ast = ml_progLib.get_prog kernel_state;
Definition inet_ast_def:
  inet_ast = ^kernel_ast
End
Theorem inet_declarations =
  ml_progLib.get_Decls_thm kernel_state |> PURE_REWRITE_RULE [GSYM inet_ast_def]
Theorem inet_parse_roundtrip = Q.INST [`ds` |-> `inet_ast`] serialize_kernel_roundtrip
