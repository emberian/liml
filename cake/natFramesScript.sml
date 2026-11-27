Theory natFrames
Ancestors
  list option pair

(* Successful prefix parsers return the untouched suffix for the next
   frame. A count can be zero, and natural data can use every value. *)
Definition take_fields_def:
  take_fields 0 (xs:num list) = SOME ([],xs) /\
  take_fields (SUC n) [] = NONE /\
  take_fields (SUC n) (x::xs) =
    case take_fields n xs of
      NONE => NONE
    | SOME (front,back) => SOME (x::front,back)
End

Definition take_rows_def:
  take_rows width 0 xs = SOME ([],xs) /\
  take_rows width (SUC count) xs =
    case take_fields width xs of
      NONE => NONE
    | SOME (row,more) =>
      case take_rows width count more of
        NONE => NONE
      | SOME (rows,tail) => SOME (row::rows,tail)
End

Definition take_pairs_def:
  take_pairs 0 (xs:num list) = SOME ([],xs) /\
  take_pairs (SUC n) [] = NONE /\
  take_pairs (SUC n) [x] = NONE /\
  take_pairs (SUC n) (x::y::xs) =
    case take_pairs n xs of
      NONE => NONE
    | SOME (rest,tail) => SOME ((x,y)::rest,tail)
End

Definition pack_pairs_def:
  pack_pairs ([]:(num # num) list) = [] /\
  pack_pairs ((x,y)::ps) = x::y::pack_pairs ps
End

Theorem take_fields_append:
  !front tail. take_fields (LENGTH front) (front ++ tail) = SOME (front,tail)
Proof
  Induct >> simp[take_fields_def]
QED

Theorem take_fields_append_width:
  LENGTH front = width ==> take_fields width (front ++ tail) = SOME (front,tail)
Proof
  strip_tac >> gvs[take_fields_append]
QED

Theorem take_rows_flat:
  !rows tail. EVERY (\row. LENGTH row = width) rows ==>
    take_rows width (LENGTH rows) (FLAT rows ++ tail) = SOME (rows,tail)
Proof
  Induct >- simp[take_rows_def] >>
  rw[] >> simp[take_rows_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
               take_fields_append_width]
QED

Theorem take_pairs_pack:
  !ps tail. take_pairs (LENGTH ps) (pack_pairs ps ++ tail) = SOME (ps,tail)
Proof
  Induct >- simp[pack_pairs_def,take_pairs_def] >>
  Cases >> simp[pack_pairs_def,take_pairs_def]
QED

Theorem take_fields_sound:
  !count xs front tail. take_fields count xs = SOME (front,tail) ==>
    LENGTH front = count /\ xs = front ++ tail
Proof
  Induct >- simp[take_fields_def] >>
  Cases >> simp[take_fields_def,AllCaseEqs()] >> metis_tac[LENGTH,APPEND]
QED

Theorem take_rows_sound:
  !count xs rows tail. take_rows width count xs = SOME (rows,tail) ==>
    LENGTH rows = count /\ EVERY (\r. LENGTH r = width) rows /\ xs = FLAT rows ++ tail
Proof
  Induct >- simp[take_rows_def] >>
  simp[take_rows_def,AllCaseEqs()] >> rw[] >>
  imp_res_tac take_fields_sound >> gvs[] >> res_tac >> gvs[]
QED

Theorem take_pairs_sound:
  !count xs ps tail. take_pairs count xs = SOME (ps,tail) ==>
    LENGTH ps = count /\ xs = pack_pairs ps ++ tail
Proof
  Induct >- simp[take_pairs_def,pack_pairs_def] >>
  Cases >> simp[take_pairs_def] >> Cases_on `t` >> simp[take_pairs_def,AllCaseEqs()] >>
  rw[] >> res_tac >> gvs[pack_pairs_def]
QED

Theorem take_rows_exact:
  !width count xs rows tail. take_rows width count xs = SOME (rows,tail) <=>
    LENGTH rows = count /\ EVERY (\r. LENGTH r = width) rows /\ xs = FLAT rows ++ tail
Proof
  metis_tac[take_rows_sound,take_rows_flat]
QED

Theorem take_pairs_exact:
  !count xs ps tail. take_pairs count xs = SOME (ps,tail) <=> LENGTH ps = count /\ xs = pack_pairs ps ++ tail
Proof
  metis_tac[take_pairs_sound,take_pairs_pack]
QED
