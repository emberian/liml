Theory scopedTraceEliminationDescent
Ancestors scopedTraceElimination list rich_list option arithmetic

(* The new owner may choose any state-indexed approval policy.
   It can approve precisely the two boundary states, making every
   genuinely different interior statement independently observable. *)
Theorem std_all_receivers:
  ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
  ((!auth. ste_open auth see w st hs j = ste_open auth see w st (ste_flat st hs) j) <=>
   EVERY (λcut. cut = st \/ cut = ste_end st hs) (ste_cuts st hs) /\
   see (ste_marks st hs j) = see (ste_boundary st hs j))
Proof
  strip_tac >>
  `!auth. (ste_open auth see w st hs j = ste_open auth see w st (ste_flat st hs) j <=>
      (auth st /\ auth (ste_end st hs) ==> EVERY auth (ste_cuts st hs) /\
       see (ste_marks st hs j) = see (ste_boundary st hs j)))`
    by metis_tac[ste_flat_permission_and_observation] >>
  asm_rewrite_tac[] >> eq_tac >> strip_tac
  >- (first_x_assum (qspec_then `λcut. cut = st \/ cut = ste_end st hs` mp_tac) >> simp[]) >>
  fs[EVERY_MEM] >> metis_tac[]
QED

(* If any Boolean trace program can be a resident, every contraction that
   actually removes a cut is detectable. Even repeating the same table,
   scope and pick twice changes the length of the witnessed itinerary. *)
Triviality std_short_flat:
  ste_check w st hs /\ LENGTH hs <= 1 ==> ste_flat st hs = hs
Proof
  Cases_on `hs` >- simp[ste_flat_def] >>
  Cases_on `t` >> simp[] >> Cases_on `st` >> Cases_on `h` >>
  simp[ste_flat_def,ste_check_def,ste_end_def,ste_composite_def,ste_step_def,
       ste_rows_def,ste_scope_def,LET_THM] >>
  metis_tac[commonWitnessTableMapTheory.cwt_id_right]
QED

Theorem std_all_observers:
  ste_check w st hs /\ j < LENGTH (ste_rows (ste_end st hs)) ==>
  ((!auth (see:ste_mark list -> bool).
     ste_open auth see w st hs j = ste_open auth see w st (ste_flat st hs) j) <=>
   LENGTH hs <= 1)
Proof
  strip_tac >> reverse eq_tac >- metis_tac[std_short_flat] >>
  strip_tac >>
  qabbrev_tac `long = λ(ms:ste_mark list). LENGTH ms > 2` >>
  `!auth. ste_open auth long w st hs j = ste_open auth long w st (ste_flat st hs) j`
    by metis_tac[] >>
  `long (ste_marks st hs j) = long (ste_boundary st hs j)`
       by metis_tac[std_all_receivers] >>
  Cases_on `hs` >> gvs[Abbr `long`,ste_marks_def,ste_boundary_def,ste_before_length]
QED

(* One observer, callable on any final row. A single executable on compacted
   archives exists exactly when every checked pair with the same complete
   composed table map gives it the same authorized result at every row. *)
Theorem std_global_resident:
  ((?run. !hs j. ste_check w st hs ==>
        ste_open auth see w st hs j = run (ste_flat st hs) j) <=>
   !xs ys j. ste_check w st xs /\ ste_check w st ys /\ ste_flat st xs = ste_flat st ys ==>
     ste_open auth see w st xs j = ste_open auth see w st ys j)
Proof
  eq_tac >- metis_tac[] >> strip_tac >>
  qexists_tac `λhs j. ste_open auth see w st hs j` >> simp[] >>
  metis_tac[ste_flat_end,ste_flat_idempotent]
QED
