Theory chartSafetySynthesis
Ancestors chartSafetyGame chartSafetyLedger chartSafetyFixpoint chartSafetyArena list rich_list option pair

(* The solver visits each surviving state once per synchronous round and
   records the round of removal. Zip those shared marks against the state IDs. *)
Definition cgk_pairs_def:
  cgk_pairs ([]:num list) (marks:num option list) = [] /\
  cgk_pairs (i::ids) [] = [] /\
  cgk_pairs (i::ids) (m::marks) =
    (case m of NONE => cgk_pairs ids marks | SOME r => (i,r)::cgk_pairs ids marks)
End
Theorem cgk_pairs_map:
  !ids. cgk_pairs ids (MAP f ids) = cg_assign f ids
Proof Induct >> simp[cgk_pairs_def,cg_assign_def] >> gen_tac >> Cases_on `f h` >> simp[]
QED
Definition cgk_solve_def:
  cgk_solve states charts =
    if cg_wellformed states charts then
      let arena = cg_reduce states charts;
          (win,marks) = cs_run_ledger arena;
          ids = COUNT_LIST (LENGTH states)
      in SOME (win,cg_assign (cg_choose_in states charts arena win) ids,cgk_pairs ids marks)
    else NONE
End
Theorem cgk_solve_exact:
  cgk_solve states charts = cg_solution states charts
Proof simp[cgk_solve_def,cg_solution_def,cs_run_ledger_correct,cgk_pairs_map]
QED
