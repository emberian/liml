Theory scopedFamilyExprWords
Ancestors scopedReplyFamily list option pair arithmetic

(* Emit into an arbitrary suffix so a deeply left-associated expression
   takes one cons per output word. The public wire value has no suffix. *)
Definition sfw_emit_def:
  sfw_emit (SFLit n) ys = 0n::n::ys /\
  sfw_emit (SFBool b) ys = 1::(if b then 1 else 0)::ys /\
  sfw_emit SFArg ys = 2::ys /\
  sfw_emit SFResult ys = 3::ys /\
  sfw_emit (SFReceipt col) ys = 4::col::ys /\
  sfw_emit (SFJournal i col) ys = 5::i::col::ys /\
  sfw_emit (SFAdd a b) ys = 6::sfw_emit a (sfw_emit b ys) /\
  sfw_emit (SFEq a b) ys = 7::sfw_emit a (sfw_emit b ys) /\
  sfw_emit (SFIf c a b) ys = 8::sfw_emit c (sfw_emit a (sfw_emit b ys))
End

Definition sfw_expr_def:
  sfw_expr e = sfw_emit e []
End

Theorem sfw_emit_append:
  !ys zs. sfw_emit e (ys ++ zs) = sfw_emit e ys ++ zs
Proof Induct_on `e` >> simp[sfw_emit_def]
QED

Theorem sfw_expr_append:
  sfw_expr e ++ ys = sfw_emit e ys
Proof
  simp[sfw_expr_def,GSYM sfw_emit_append]
QED

Definition sfw_leaf_def:
  sfw_leaf tag (ws:num list) =
    if tag = 0 then (case ws of n::r => SOME (SFLit n,r) | _ => NONE)
    else if tag = 1 then (case ws of b::r =>
      (if b < 2 then SOME (SFBool (b = 1),r) else NONE) | _ => NONE)
    else if tag = 2 then SOME (SFArg,ws)
    else if tag = 3 then SOME (SFResult,ws)
    else if tag = 4 then (case ws of c::r => SOME (SFReceipt c,r) | _ => NONE)
    else if tag = 5 then (case ws of i::c::r => SOME (SFJournal i c,r) | _ => NONE)
    else NONE
End

Theorem sfw_leaf_sound:
  sfw_leaf tag ws = SOME (e,rest) ==> tag::ws = sfw_emit e rest
Proof
  rw[sfw_leaf_def] >> BasicProvers.every_case_tac >> gvs[sfw_emit_def] >> decide_tac
QED

Definition sfw_binary_def:
  sfw_binary parse build ws =
    OPTION_BIND (parse ws) (λ(a,xs).
      OPTION_MAP (λ(b,ys). (build a b,ys)) (parse xs))
End

Definition sfw_ternary_def:
  sfw_ternary parse build ws =
    OPTION_BIND (parse ws) (λ(c,xs). sfw_binary parse (build c) xs)
End

Theorem sfw_binary_some:
  sfw_binary f g ws = SOME (e,r) <=>
  ?a b xs. f ws = SOME (a,xs) /\ f xs = SOME (b,r) /\ e = g a b
Proof
  simp[sfw_binary_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,EXISTS_PROD] >> metis_tac[]
QED

Theorem sfw_ternary_some:
  sfw_ternary f g ws = SOME (e,r) <=>
  ?c a b xs ys. f ws = SOME (c,xs) /\ f xs = SOME (a,ys) /\
                f ys = SOME (b,r) /\ e = g c a b
Proof
  simp[sfw_ternary_def,OPTION_BIND_SOME,EXISTS_PROD,sfw_binary_some] >> metis_tac[]
QED

(* The fuel bounds nesting depth; each descendant starts strictly after
   its parent's tag. No count on the wire can force extra recursion. *)
Definition sfw_take_def:
  sfw_take 0 (ws:num list) = NONE /\
  sfw_take (SUC n) [] = NONE /\
  sfw_take (SUC n) (tag::ws) =
    if tag = 6 then sfw_binary (sfw_take n) SFAdd ws
    else if tag = 7 then sfw_binary (sfw_take n) SFEq ws
    else if tag = 8 then sfw_ternary (sfw_take n) SFIf ws
    else sfw_leaf tag ws
End

Theorem sfw_take_sound:
  !n ws e rest. sfw_take n ws = SOME (e,rest) ==> ws = sfw_emit e rest
Proof
  Induct >> simp[sfw_take_def] >> Cases_on `ws` >> simp[sfw_take_def] >>
  rw[] >> gvs[sfw_binary_some,sfw_ternary_some] >>
  TRY (metis_tac[sfw_leaf_sound]) >> res_tac >> gvs[sfw_emit_def]
QED

Theorem sfw_emit_length:
  !r. LENGTH (sfw_emit e r) = LENGTH (sfw_expr e) + LENGTH r
Proof
  simp[GSYM sfw_expr_append]
QED

Theorem sfw_expr_lengths:
  LENGTH (sfw_expr (SFLit x)) = 2 /\
  LENGTH (sfw_expr (SFBool q)) = 2 /\
  LENGTH (sfw_expr SFArg) = 1 /\
  LENGTH (sfw_expr SFResult) = 1 /\
  LENGTH (sfw_expr (SFReceipt j)) = 2 /\
  LENGTH (sfw_expr (SFJournal i j)) = 3 /\
  LENGTH (sfw_expr (SFAdd a b)) = SUC (LENGTH (sfw_expr a) + LENGTH (sfw_expr b)) /\
  LENGTH (sfw_expr (SFEq a b)) = SUC (LENGTH (sfw_expr a) + LENGTH (sfw_expr b)) /\
  LENGTH (sfw_expr (SFIf c a b)) =
    SUC (LENGTH (sfw_expr c) + (LENGTH (sfw_expr a) + LENGTH (sfw_expr b)))
Proof
  rpt conj_tac >> simp[Once sfw_expr_def,sfw_emit_def,sfw_emit_length]
QED

Theorem sfw_expr_nonempty[simp]:
  sfw_expr e <> []
Proof Cases_on `e` >> simp[sfw_expr_def,sfw_emit_def]
QED

Theorem sfw_take_emitted:
  !e n rest. LENGTH (sfw_expr e) <= n ==>
    sfw_take n (sfw_emit e rest) = SOME (e,rest)
Proof
  Induct >> Cases_on `n` >> simp[sfw_expr_lengths,sfw_emit_def,sfw_take_def,sfw_leaf_def] >>
  rpt strip_tac >>
  TRY (IF_CASES_TAC >> simp[]) >>
  TRY (`LENGTH (sfw_expr e) <= n' /\ LENGTH (sfw_expr e') <= n'` by decide_tac) >>
  TRY (`LENGTH (sfw_expr e'') <= n'` by decide_tac) >>
  simp[sfw_binary_def,sfw_ternary_def]
QED

Definition sfw_get_expr_def:
  sfw_get_expr ws = sfw_take (LENGTH ws) ws
End

Theorem sfw_get_expr_exact:
  sfw_get_expr ws = SOME (e,rest) <=> ws = sfw_expr e ++ rest
Proof
  rw[sfw_get_expr_def,sfw_expr_append] >> eq_tac >> strip_tac
  >- metis_tac[sfw_take_sound] >>
  gvs[] >> irule sfw_take_emitted >> simp[sfw_emit_length]
QED

Theorem sfw_get_put_expr[simp]:
  sfw_get_expr (sfw_expr e ++ rest) = SOME (e,rest)
Proof simp[sfw_get_expr_exact]
QED

Theorem sfw_expr_injective[simp]:
  sfw_expr e = sfw_expr f <=> e = f
Proof
  metis_tac[APPEND_NIL,sfw_get_put_expr,SOME_11,PAIR_EQ]
QED
