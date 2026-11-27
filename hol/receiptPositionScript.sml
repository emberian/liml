Theory receiptPosition
Ancestors
  list arithmetic pair

(* A permutation of a journal moves both events and their certificates.
   A continuation that identifies evidence by a binder must move that
   binder as well. The adjacent exchange requires two existing positions. *)
Definition bx_swap_def:
  bx_swap n [] = [] /\
  bx_swap 0 [x] = [x] /\
  bx_swap 0 (x::y::xs) = y::x::xs /\
  bx_swap (SUC n) (x::xs) = x::bx_swap n xs
End

Definition bx_cursor_def:
  bx_cursor (n:num) (i:num) = if i = n then SUC n else if i = SUC n then n else i
End

Theorem bx_cursor_suc[simp]:
  bx_cursor (SUC n) (SUC i) = SUC (bx_cursor n i)
Proof
  rw[bx_cursor_def] >> decide_tac
QED

Theorem bx_length[simp]:
  !xs. LENGTH (bx_swap n xs) = LENGTH xs
Proof
  Induct_on `n` >> Cases_on `xs` >> simp[bx_swap_def] >>
  Cases_on `t` >> simp[bx_swap_def]
QED

Theorem bx_cursor_inverse[simp]:
  bx_cursor n (bx_cursor n i) = i
Proof
  rw[bx_cursor_def] >> simp[]
QED

Theorem bx_cursor_bound:
  SUC n < bound ==> (bx_cursor n i < bound <=> i < bound)
Proof
  rw[bx_cursor_def] >> decide_tac
QED

Theorem bx_inverse[simp]:
  !xs. bx_swap n (bx_swap n xs) = xs
Proof
  Induct_on `n` >> Cases_on `xs` >> simp[bx_swap_def] >>
  Cases_on `t` >> simp[bx_swap_def]
QED

Theorem bx_lookup:
  !xs i. SUC n < LENGTH xs /\ i < LENGTH xs ==>
         EL (bx_cursor n i) (bx_swap n xs) = EL i xs
Proof
  Induct_on `n`
  >- (Cases_on `xs` >> simp[] >> Cases_on `t` >> simp[] >>
      Cases_on `i` >> simp[bx_cursor_def,bx_swap_def] >>
      Cases_on `n` >> simp[bx_cursor_def]) >>
  Cases_on `xs` >> simp[] >> Cases_on `i` >> simp[bx_swap_def] >> simp[bx_cursor_def]
QED

Theorem bx_relation:
  !xs ys. LIST_REL R xs ys ==> LIST_REL R (bx_swap n xs) (bx_swap n ys)
Proof
  Induct_on `n`
  >- (Cases_on `xs` >> Cases_on `ys` >> simp[bx_swap_def] >>
      Cases_on `t` >> Cases_on `t'` >> simp[bx_swap_def]) >>
  Cases_on `xs` >> Cases_on `ys` >> simp[bx_swap_def]
QED

(* Scope-dependence is explicit: a fiber specifies evidence for every
   event together with a continuation that has selected one of those rows. *)
Definition bx_fiber_def:
  bx_fiber R observer xs ys i <=>
    LIST_REL R xs ys /\ i < LENGTH xs /\ observer (EL i xs) (EL i ys)
End

Theorem bx_receipt_exchange:
  SUC n < LENGTH xs ==>
    (bx_fiber R observer (bx_swap n xs) (bx_swap n ys) (bx_cursor n i) <=>
     bx_fiber R observer xs ys i)
Proof
  strip_tac >> rw[bx_fiber_def] >> eq_tac >> strip_tac
  >- (
    `LIST_REL R xs ys` by metis_tac[bx_relation,bx_inverse] >>
    `LENGTH xs = LENGTH ys` by metis_tac[LIST_REL_LENGTH] >>
    metis_tac[bx_lookup,bx_cursor_bound])
  >> `LENGTH xs = LENGTH ys` by metis_tac[LIST_REL_LENGTH] >>
  metis_tac[bx_relation,bx_lookup,bx_cursor_bound]
QED

Theorem bx_braid:
  bx_swap 0 (bx_swap 1 (bx_swap 0 (a::b::c::xs))) = c::b::a::xs /\
  bx_swap 1 (bx_swap 0 (bx_swap 1 (a::b::c::xs))) = c::b::a::xs
Proof
  EVAL_TAC
QED

Theorem bx_cursor_braid:
  bx_cursor 0 (bx_cursor 1 (bx_cursor 0 i)) =
  bx_cursor 1 (bx_cursor 0 (bx_cursor 1 i))
Proof
  rw[bx_cursor_def] >> decide_tac
QED

(* For observers which read the entire ordered word, reindex the observer by
   the inverse. Both walls of the braid pull back the same continuation. *)
Definition bx_pull_def:
  bx_pull n observer xs ys i = observer (bx_swap n xs) (bx_swap n ys) (bx_cursor n i)
End

Theorem bx_pull_beta:
  bx_pull n observer (bx_swap n xs) (bx_swap n ys) (bx_cursor n i) = observer xs ys i
Proof
  simp[bx_pull_def]
QED

Theorem bx_continuation_braid:
  bx_pull 0 (bx_pull 1 (bx_pull 0 observer)) (a::b::c::xs) (u::v::w::ys) i =
  bx_pull 1 (bx_pull 0 (bx_pull 1 observer)) (a::b::c::xs) (u::v::w::ys) i
Proof
  simp[bx_pull_def,bx_braid,bx_cursor_braid]
QED

Theorem bx_observer_counterexample:
  EL 0 (bx_swap 0 [17n;23]) <> EL 0 [17;23] /\
  EL (bx_cursor 0 0) (bx_swap 0 [17n;23]) = EL 0 [17;23]
Proof
  EVAL_TAC
QED

(* All exchange words have an effective semantic normal form: read off the
   original positions of their output. This compares entire routes, even
   when no common sequence of elementary braid rewrites is supplied. *)
Definition bx_reorder_def:
  bx_reorder [] xs = xs /\
  bx_reorder (n::ns) xs = bx_reorder ns (bx_swap n xs)
End

Definition bx_forward_def:
  bx_forward [] i = i /\
  bx_forward (n::ns) i = bx_forward ns (bx_cursor n i)
End

Definition bx_backward_def:
  bx_backward [] i = i /\
  bx_backward (n::ns) i = bx_cursor n (bx_backward ns i)
End

Definition bx_allowed_def:
  bx_allowed length ns <=> EVERY (\n. SUC n < length) ns
End

Definition bx_normal_def:
  bx_normal size ns = bx_reorder ns (GENLIST (\i. i) size)
End

Theorem bx_reorder_length[simp]:
  !xs. LENGTH (bx_reorder ns xs) = LENGTH xs
Proof
  Induct_on `ns` >> simp[bx_reorder_def]
QED

Theorem bx_route_inverse[simp]:
  !i. bx_backward ns (bx_forward ns i) = i /\
      bx_forward ns (bx_backward ns i) = i
Proof
  Induct_on `ns` >> simp[bx_forward_def,bx_backward_def]
QED

Theorem bx_route_bounds:
  !i. bx_allowed sz ns ==>
      ((bx_forward ns i < sz <=> i < sz) /\
       (bx_backward ns i < sz <=> i < sz))
Proof
  Induct_on `ns` >> simp[bx_allowed_def,bx_backward_def,bx_forward_def] >>
  metis_tac[bx_cursor_bound,bx_allowed_def]
QED

Theorem bx_route_lookup:
  !xs i. bx_allowed (LENGTH xs) ns /\ i < LENGTH xs ==>
         EL i (bx_reorder ns xs) = EL (bx_backward ns i) xs
Proof
  Induct_on `ns` >> simp[bx_backward_def,bx_reorder_def,bx_allowed_def] >>
  rpt strip_tac >>
  `bx_backward ns i < LENGTH xs` by metis_tac[bx_route_bounds,bx_allowed_def] >>
  metis_tac[bx_lookup,bx_cursor_bound,bx_cursor_inverse]
QED

Theorem bx_normal_lookup:
  bx_allowed sz ns /\ i < sz ==> EL i (bx_normal sz ns) = bx_backward ns i
Proof
  strip_tac >> simp[bx_normal_def,bx_route_lookup,bx_route_bounds]
QED

Theorem bx_normal_complete:
  bx_allowed sz p /\ bx_allowed sz q ==>
    (bx_normal sz p = bx_normal sz q <=>
     !i. i < sz ==> bx_backward p i = bx_backward q i)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- metis_tac[bx_normal_lookup] >>
  irule (snd (EQ_IMP_RULE (SPEC_ALL LIST_EQ_REWRITE))) >>
  simp[bx_normal_def] >> metis_tac[bx_normal_lookup,bx_normal_def]
QED

Theorem bx_coherent_word_action:
  bx_allowed sz p /\ bx_allowed sz q /\ bx_normal sz p = bx_normal sz q ==>
  (!xs:'a list. LENGTH xs = sz ==> bx_reorder p xs = bx_reorder q xs) /\
  (!i. i < sz ==> bx_forward p i = bx_forward q i)
Proof
  strip_tac >>
  `!i. i < sz ==> bx_backward p i = bx_backward q i` by metis_tac[bx_normal_complete] >>
  conj_tac
  >- (rpt strip_tac >> simp[LIST_EQ_REWRITE] >> metis_tac[bx_route_lookup]) >>
  rpt strip_tac >>
  `bx_forward p i < sz` by metis_tac[bx_route_bounds] >>
  `bx_backward q (bx_forward p i) = i` by metis_tac[bx_route_inverse] >>
  metis_tac[bx_route_inverse]
QED

Theorem bx_route_fiber:
  !xs ys i. bx_allowed (LENGTH xs) ns ==>
  (bx_fiber R observer (bx_reorder ns xs) (bx_reorder ns ys) (bx_forward ns i) <=>
   bx_fiber R observer xs ys i)
Proof
  Induct_on `ns` >> simp[bx_allowed_def,bx_forward_def,bx_reorder_def] >>
  rpt strip_tac >>
  metis_tac[bx_receipt_exchange,bx_length]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "receiptPosition");
