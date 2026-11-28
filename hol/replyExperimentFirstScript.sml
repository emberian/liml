Theory replyExperimentFirst
Ancestors arithmetic option

(* Search budgets in increasing order. A previously found witness bypasses
   the next search. A failed result certifies exhaustion through the cap. *)
Definition res_first_def:
  res_first 0 (search:num -> 'a option) = search 0 /\
  res_first (SUC n) search =
    case res_first n search of NONE => search (SUC n) | SOME w => SOME w
End

Triviality res_at_successor:
  (!i. i <= SUC n ==> P i) <=> (!i. i <= n ==> P i) /\ P (SUC n)
Proof
  `!i. i <= SUC n <=> i <= n \/ i = SUC n` by decide_tac >>
  metis_tac[]
QED

Theorem res_first_none:
  !cap. res_first cap search = NONE <=> !i. i <= cap ==> search i = NONE
Proof
  Induct >> simp[res_first_def,res_at_successor] >>
  Cases_on `res_first cap search` >> gvs[] >> metis_tac[]
QED

Triviality res_candidate_suc:
  (?i. i <= SUC n /\ search i = SOME w /\ !j. j < i ==> search j = NONE) <=>
  (?i. i <= n /\ search i = SOME w /\ !j. j < i ==> search j = NONE) \/
  (search (SUC n) = SOME w /\ !j. j <= n ==> search j = NONE)
Proof
  `!i. i <= SUC n <=> i <= n \/ i = SUC n` by decide_tac >>
  metis_tac[LESS_EQ_IFF_LESS_SUC]
QED

Theorem res_first_some:
  !cap w. res_first cap search = SOME w <=>
    ?i. i <= cap /\ search i = SOME w /\ !j. j < i ==> search j = NONE
Proof
  Induct >- simp[res_first_def] >> gen_tac >>
  pure_rewrite_tac [res_first_def,res_candidate_suc,GSYM res_first_none] >>
  Cases_on `res_first cap search` >> fs[] >> metis_tac[]
QED
