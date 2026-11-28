Theory holeAffineGuardRows
Ancestors gcd divides arithmetic list pair

(* Each row compares the coefficients of a single coordinate. Both sides
   use the same environment, even when a coordinate appears repeatedly. *)
Definition hag_left_def:
  hag_left (e:num -> num) ([]:(num # num # num) list) = 0n /\
  hag_left e ((i,l,r)::rows) = l * e i + hag_left e rows
End

Definition hag_right_def:
  hag_right (e:num -> num) ([]:(num # num # num) list) = 0n /\
  hag_right e ((i,l,r)::rows) = r * e i + hag_right e rows
End

Definition hag_gap_def:
  hag_gap l r = if l <= r then r - l else l - r
End

Definition hag_modulus_def:
  hag_modulus ([]:(num # num # num) list) = 0n /\
  hag_modulus ((i,l,r)::rows) = gcd (hag_gap l r) (hag_modulus rows)
End

Definition hag_reject_def:
  hag_reject c d rows =
    ((c < d /\ EVERY (λ(i,l,r). l <= r) rows) \/
     (d < c /\ EVERY (λ(i,l,r). r <= l) rows) \/
     let g = hag_modulus rows in g <> 0 /\ c MOD g <> d MOD g)
End

Theorem hag_rows_domination:
  !rows. (EVERY (λ(i,l,r). l <= r) rows ==> hag_left e rows <= hag_right e rows) /\
         (EVERY (λ(i,l,r). r <= l) rows ==> hag_right e rows <= hag_left e rows)
Proof
  Induct >- simp[hag_left_def,hag_right_def] >> qx_gen_tac `h` >> PairCases_on `h` >>
  simp[hag_left_def,hag_right_def] >> metis_tac[LESS_EQ_LESS_EQ_MONO,LESS_MONO_MULT]
QED

Triviality hag_gap_congruent:
  0 < g /\ divides g (hag_gap l r) ==> MODEQ g l r
Proof
  simp[hag_gap_def,MODEQ_NONZERO_MODEQUALITY] >> rw[] >>
  metis_tac[MODEQ_NONZERO_MODEQUALITY,MOD_EQ,DIVIDES_MOD_0,NOT_LESS_EQUAL,LT_IMP_LE]
QED

(* Any common divisor of the gaps is an invariant, including after weighted
   sums with arbitrary environment values. *)
Theorem hag_rows_congruent:
  !rows g. 0 < g /\ divides g (hag_modulus rows) ==>
    MODEQ g (hag_left e rows) (hag_right e rows)
Proof
  Induct >- simp[hag_left_def,hag_right_def,MODEQ_REFL] >> qx_gen_tac `h` >> PairCases_on `h` >>
  simp[hag_modulus_def,hag_left_def,hag_right_def] >> rpt strip_tac >>
  irule MODEQ_PLUS_CONG >> conj_tac
  >- (irule MODEQ_MULT_CONG >> simp[MODEQ_REFL] >> irule hag_gap_congruent >>
      metis_tac[DIVIDES_TRANS,GCD_IS_GREATEST_COMMON_DIVISOR]) >>
  first_x_assum irule >> metis_tac[DIVIDES_TRANS,GCD_IS_GREATEST_COMMON_DIVISOR]
QED

Triviality hag_cancel:
  c + l = d + r /\ MODEQ g l r ==> MODEQ g c d
Proof
  simp[MODEQ_DEF] >> strip_tac >> qexistsl_tac [`b`,`a`] >> decide_tac
QED

Theorem hag_reject_sound:
  hag_reject c d rows ==> c + hag_left e rows <> d + hag_right e rows
Proof
  simp[hag_reject_def,LET_THM] >> strip_tac >> strip_tac
  >- (mp_tac (Q.SPEC `rows` hag_rows_domination) >> simp[] >> decide_tac)
  >- (mp_tac (Q.SPEC `rows` hag_rows_domination) >> simp[] >> decide_tac) >>
  `0 < hag_modulus rows` by decide_tac >>
  `MODEQ (hag_modulus rows) (hag_left e rows) (hag_right e rows)`
    by simp[hag_rows_congruent] >>
  metis_tac[hag_cancel,MODEQ_NONZERO_MODEQUALITY]
QED
