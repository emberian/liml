Theory witnessFrames
Ancestors
  natFrames list pair

(* An observation class is an ordered list of event ids and finite
   acceptance sets. A length before each set retains its boundary, including
   a case whose acceptance set is empty. *)
Definition pack_cases_def:
  pack_cases ([]:(num # num list) list) = [] /\
  pack_cases ((id,choices)::rows) =
    id :: LENGTH choices :: (choices ++ pack_cases rows)
End

Definition take_cases_def:
  take_cases 0 (xs:num list) = SOME ([],xs) /\
  take_cases (SUC n) [] = NONE /\
  take_cases (SUC n) [id] = NONE /\
  take_cases (SUC n) (id::size::xs) =
    case take_fields size xs of
      NONE => NONE
    | SOME (choices,rest) =>
      case take_cases n rest of
        NONE => NONE
      | SOME (rows,tail) => SOME ((id,choices)::rows,tail)
End

Theorem take_cases_pack:
  !rows tail. take_cases (LENGTH rows) (pack_cases rows ++ tail) = SOME (rows,tail)
Proof
  Induct >- simp[pack_cases_def,take_cases_def] >>
  Cases >> simp[pack_cases_def,take_cases_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                take_fields_append]
QED

Theorem take_cases_sound:
  !n xs rows tail. take_cases n xs = SOME (rows,tail) ==>
    LENGTH rows = n /\ xs = pack_cases rows ++ tail
Proof
  Induct >- simp[take_cases_def,pack_cases_def] >>
  Cases >> simp[take_cases_def] >> Cases_on `t` >> simp[take_cases_def,AllCaseEqs()] >>
  rw[] >> imp_res_tac take_fields_sound >> res_tac >> gvs[pack_cases_def]
QED

Theorem take_cases_exact:
  !n xs rows tail. take_cases n xs = SOME (rows,tail) <=>
    LENGTH rows = n /\ xs = pack_cases rows ++ tail
Proof
  metis_tac[take_cases_sound,take_cases_pack]
QED
