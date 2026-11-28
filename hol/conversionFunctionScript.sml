Theory conversionFunction
Ancestors
  conversionFunctionLinkSyntax list option pair arithmetic

(* Pure computation assembles a conversion script. An address value can
   name a pool slot or a phase relative to the eventual receiving cut. *)
Datatype:
  fc_ty = FCScriptTy | FCAddrTy | FCArrow fc_ty fc_ty
End

Datatype:
  fc_term = FCVar num | FCLam fc_ty fc_term | FCApp fc_term fc_term
          | FCScript ('a cf_tree) | FCAddr cf_ref | FCDo fc_term 'a
          | FCSeq fc_term fc_term | FCIf fc_term num num fc_term fc_term
End

(* All closures are inductive data. An environment can itself contain
   closures, with their original open bodies and lexical environments. *)
Datatype:
  fc_value = FCCode ('a cf_tree) | FCAddress cf_ref
           | FCClosure fc_ty ('a fc_term) (fc_value list)
End

Definition fc_infer_def:
  fc_infer G (FCVar i) = oEL i G /\
  fc_infer G (FCLam A body) = OPTION_MAP (FCArrow A) (fc_infer (A::G) body) /\
  fc_infer G (FCApp f x) =
    (case fc_infer G f of SOME (FCArrow A B) =>
       if fc_infer G x = SOME A then SOME B else NONE | _ => NONE) /\
  fc_infer G (FCScript p) = SOME FCScriptTy /\
  fc_infer G (FCAddr r) = SOME FCAddrTy /\
  fc_infer G (FCDo r op) =
    (if fc_infer G r = SOME FCAddrTy then SOME FCScriptTy else NONE) /\
  fc_infer G (FCSeq p q) =
    (if fc_infer G p = SOME FCScriptTy /\ fc_infer G q = SOME FCScriptTy
     then SOME FCScriptTy else NONE) /\
  fc_infer G (FCIf r ix w p q) =
    (if fc_infer G r = SOME FCAddrTy /\ fc_infer G p = SOME FCScriptTy /\
        fc_infer G q = SOME FCScriptTy then SOME FCScriptTy else NONE)
End

Inductive fc_eval:
  (!env i v. oEL i env = SOME v ==> fc_eval env (FCVar i) v) /\
  (!env A b. fc_eval env (FCLam A b) (FCClosure A b env)) /\
  (!env f x A b captured arg result.
    fc_eval env f (FCClosure A b captured) /\ fc_eval env x arg /\
    fc_eval (arg::captured) b result ==> fc_eval env (FCApp f x) result) /\
  (!env p. fc_eval env (FCScript p) (FCCode p)) /\
  (!env r. fc_eval env (FCAddr r) (FCAddress r)) /\
  (!env r op whereat. fc_eval env r (FCAddress whereat) ==>
    fc_eval env (FCDo r op) (FCCode (CFNext whereat op CFStop))) /\
  (!env p q a b. fc_eval env p (FCCode a) /\ fc_eval env q (FCCode b) ==>
    fc_eval env (FCSeq p q) (FCCode (cf_join a b))) /\
  (!env r ix w p q whereat a b. fc_eval env r (FCAddress whereat) /\
    fc_eval env p (FCCode a) /\ fc_eval env q (FCCode b) ==>
    fc_eval env (FCIf r ix w p q) (FCCode (CFCase whereat ix w a b)))
End

Definition fc_apply_def:
  fc_apply f x v <=>
    ?A body captured. f = FCClosure A body captured /\ fc_eval (x::captured) body v
End

Theorem fc_eval_application:
  fc_eval env (FCApp f x) v <=>
    ?A body captured arg. fc_eval env f (FCClosure A body captured) /\
      fc_eval env x arg /\ fc_eval (arg::captured) body v
Proof CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [fc_eval_cases])) >> simp[] >> metis_tac[]
QED

Theorem fc_eval_beta:
  fc_eval env (FCApp (FCLam A b) x) v <=>
  ?arg. fc_eval env x arg /\ fc_eval (arg::env) b v
Proof
  simp[fc_eval_application] >>
  `!B body captured. fc_eval env (FCLam A b) (FCClosure B body captured) <=>
     A = B /\ b = body /\ env = captured`
    by (rpt gen_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [fc_eval_cases])) >> simp[] >> metis_tac[]) >>
  metis_tac[]
QED

(* The budget bounds derivation height. Each independent child of a
   constructor receives the same smaller bound, including the closure body. *)
Definition fc_run_def:
  fc_run 0 env t = NONE /\
  fc_run (SUC n) env t =
    case t of
      FCVar i => oEL i env
    | FCLam A b => SOME (FCClosure A b env)
    | FCApp f x =>
        (case (fc_run n env f, fc_run n env x) of
           (SOME (FCClosure A body captured), SOME arg) => fc_run n (arg::captured) body
         | _ => NONE)
    | FCScript p => SOME (FCCode p)
    | FCAddr r => SOME (FCAddress r)
    | FCDo r op =>
        (case fc_run n env r of SOME (FCAddress a) => SOME (FCCode (CFNext a op CFStop))
                              | _ => NONE)
    | FCSeq p q =>
        (case (fc_run n env p, fc_run n env q) of
           (SOME (FCCode a), SOME (FCCode b)) => SOME (FCCode (cf_join a b))
         | _ => NONE)
    | FCIf r ix w p q =>
        (case (fc_run n env r,fc_run n env p,fc_run n env q) of
           (SOME (FCAddress a), SOME (FCCode yes), SOME (FCCode no)) =>
                    SOME (FCCode (CFCase a ix w yes no))
         | _ => NONE)
End
