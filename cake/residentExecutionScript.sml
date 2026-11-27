Theory residentExecution
Ancestors
  residentSource residentExpr vatWire list option

(* These are the two calls a resident makes when filling an open question.
   The evaluator sees the new statement only after its question matches.
   The conclusion ranges over source expressions, including failed reads. *)
Theorem resident_wire_source:
  EVERY (\row. LENGTH row = 8) rows ==>
  vat_wire (8::LENGTH rows::(FLAT rows ++ compile_source e)) =
    (case interpret rows e of NONE => [0] | SOME n => [1;n])
Proof
  simp[wire_eval_expr,source_lowering_correct]
QED

Theorem resident_wire_fill:
  LENGTH q = 7 /\ EVERY (\row. LENGTH row = 8) env ==>
  ((vat_wire (7::(q ++ row)) = [1] /\
    vat_wire (8::LENGTH (env ++ [row])::
              (FLAT (env ++ [row]) ++ compile_source e)) = [1;n]) <=>
   (?v. row = q ++ [v]) /\ interpret (env ++ [row]) e = SOME n)
Proof
  strip_tac >> Cases_on `admit_row q row`
  >- (`?v. row = q ++ [v]` by metis_tac[admission_exact] >>
      `EVERY (\r. LENGTH r = 8) (env ++ [row])` by fs[] >>
      Cases_on `interpret (env ++ [row]) e` >>
      simp[wire_admit_row,resident_wire_source])
  >> `~(?v. row = q ++ [v])` by metis_tac[admission_exact] >>
     simp[wire_admit_row]
QED
