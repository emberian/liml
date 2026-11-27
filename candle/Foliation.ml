(* A view is the predicate selecting the current fiber. "has" may itself ask
   whether there exists a witness accepted by the resident for that demand. *)
let fol_all = new_definition
  `fol_all (view:A->bool) has <=> !x. view x ==> has x`;;
let fol_some = new_definition
  `fol_some (view:A->bool) has <=> ?x. view x /\ has x`;;

(* An arbitrary replacement can remove old members and add new ones.
   Old membership is decidable, as it is for the finite executable cuts. *)
let FOL_EXACT_RESIDUAL = prove
  (`!(old:A->bool) now has.
      (!x. old x \/ ~old x) /\ fol_all old has ==>
        (fol_all now has <=> fol_all (\x. now x /\ ~old x) has)`,
   REWRITE_TAC [fol_all] THEN REPEAT GEN_TAC THEN
   DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "decide") (LABEL_TAC "covered")) THEN
   EQ_TAC THENL
    [DISCH_THEN (LABEL_TAC "now") THEN X_GEN_TAC `x:A` THEN STRIP_TAC THEN
     USE_THEN "now" (fun th -> MATCH_MP_TAC (SPEC `x:A` th)) THEN ASM_REWRITE_TAC [];
     DISCH_THEN (LABEL_TAC "residual") THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
     USE_THEN "decide" (fun th -> DISJ_CASES_TAC (SPEC `x:A` th)) THENL
      [USE_THEN "covered" (fun th -> MATCH_MP_TAC (SPEC `x:A` th));
       USE_THEN "residual" (fun th -> MATCH_MP_TAC (SPEC `x:A` th))] THEN
     ASM_REWRITE_TAC []]);;

(* The original witness remains usable wherever it is still in the fiber
   and its evidence is still accepted. This even gives the same witness. *)
let FOL_RETAINED_WITNESS = prove
  (`!(view:A->bool) (accepts:A->B->bool) x w.
       view x /\ accepts x w ==> fol_some view (\y. y = x /\ accepts y w)`,
   REWRITE_TAC [fol_some] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC []);;

(* All observer predicates retain their universal answers exactly when the
   observation images agree; arbitrary unseen predicates may distinguish them. *)
let FOL_ALL_OBSERVERS = prove
  (`!(i:A->bool) j.
     (!p. fol_all i p <=> fol_all j p) <=> (!x. i x <=> j x)`,
   REWRITE_TAC [fol_all] THEN REPEAT GEN_TAC THEN EQ_TAC THENL
    [DISCH_THEN (fun th -> MP_TAC (SPEC `j:A->bool` th) THEN
                           MP_TAC (SPEC `i:A->bool` th)) THEN ITAUT_TAC;
     ITAUT_TAC]);;

let fol_regraft = new_definition
  `fol_regraft (current:S->G->bool) (ready:S->bool) (step:S->S->bool)
              token source target <=>
   current source token /\ ready source /\ step source target`;;

let FOL_REVOKED_REGRAFT = prove
  (`!(current:S->G->bool) ready step token source.
      ~(current source token) ==>
      ~(?target. fol_regraft current ready step token source target)`,
   REWRITE_TAC [fol_regraft] THEN ITAUT_TAC);;

(* Old coverage holds although growth creates a real unmet obligation. *)
let FOL_BIRTH_COUNTEREXAMPLE = prove
  (`fol_all (\x:bool. x) (\x. x) /\ ~(fol_all (\x:bool. T) (\x. x))`,
   CONJ_TAC THENL
    [REWRITE_TAC [fol_all] THEN ITAUT_TAC;
     REWRITE_TAC [fol_all] THEN DISCH_THEN (MP_TAC o SPEC `F`) THEN REWRITE_TAC []]);;
