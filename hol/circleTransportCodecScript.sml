Theory circleTransportCodec
Ancestors circleTransport list

Definition ct_put_int_def:
  ct_put_int (CPos n) = [0n;n] /\
  ct_put_int (CNeg n) = [1;n]
End

Definition ct_get_int_def:
  ct_get_int ([] : num list) = NONE /\
  ct_get_int [tag] = NONE /\
  ct_get_int (tag::n::rest) =
    if tag = 0 then SOME (CPos n,rest)
    else if tag = 1 then SOME (CNeg n,rest)
    else NONE
End

Theorem ct_get_put_int[simp]:
  ct_get_int (ct_put_int z ++ rest) = SOME (z,rest)
Proof
  Cases_on `z` >> simp[ct_get_int_def,ct_put_int_def]
QED

Theorem ct_get_int_exact:
  ct_get_int xs = SOME (z,rest) <=> xs = ct_put_int z ++ rest
Proof
  eq_tac >> simp[] >>
  Cases_on `xs` >> simp[ct_get_int_def] >>
  Cases_on `t` >> simp[ct_get_int_def] >>
  BasicProvers.every_case_tac >> simp[] >> strip_tac >> gvs[ct_put_int_def]
QED

Definition ct_emit_ints_def:
  ct_emit_ints [] = [] /\
  ct_emit_ints (z::zs) = ct_put_int z ++ ct_emit_ints zs
End

Definition ct_take_ints_def:
  ct_take_ints 0 xs = SOME ([],xs) /\
  ct_take_ints (SUC k) xs =
    case ct_get_int xs of
      NONE => NONE
    | SOME (z,next) =>
        case ct_take_ints k next of
          NONE => NONE
        | SOME (zs,rest) => SOME (z::zs,rest)
End

Definition ct_put_path_def:
  ct_put_path zs = LENGTH zs :: ct_emit_ints zs
End

Definition ct_get_path_def:
  ct_get_path [] = NONE /\
  ct_get_path (k::xs) = ct_take_ints k xs
End

Theorem ct_take_emit_ints[simp]:
  !rest. ct_take_ints (LENGTH zs) (ct_emit_ints zs ++ rest) = SOME (zs,rest)
Proof
  Induct_on `zs` >> simp[ct_take_ints_def,ct_emit_ints_def] >>
  Cases_on `h` >> simp[ct_put_int_def,ct_get_int_def]
QED

Theorem ct_take_ints_sound:
  !xs zs rest. ct_take_ints k xs = SOME (zs,rest) ==>
               LENGTH zs = k /\ xs = ct_emit_ints zs ++ rest
Proof
  Induct_on `k` >> simp[ct_take_ints_def,ct_emit_ints_def] >>
  rpt gen_tac >> BasicProvers.every_case_tac >> simp[] >> strip_tac >> gvs[] >>
  res_tac >> gvs[ct_get_int_exact,ct_emit_ints_def,APPEND_ASSOC]
QED

Theorem ct_get_put_path[simp]:
  ct_get_path (ct_put_path zs ++ rest) = SOME (zs,rest)
Proof
  simp[ct_put_path_def,ct_get_path_def]
QED

Theorem ct_get_path_exact:
  ct_get_path xs = SOME (zs,rest) <=> xs = ct_put_path zs ++ rest
Proof
  eq_tac >> simp[] >>
  Cases_on `xs` >> simp[ct_get_path_def,ct_put_path_def] >>
  metis_tac[ct_take_ints_sound]
QED

Theorem ct_put_int_injective[simp]:
  ct_put_int x = ct_put_int y <=> x = y
Proof
  metis_tac[APPEND_NIL,ct_get_put_int,optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Theorem ct_put_path_injective[simp]:
  ct_put_path xs = ct_put_path ys <=> xs = ys
Proof
  metis_tac[APPEND_NIL,ct_get_put_path,optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED
