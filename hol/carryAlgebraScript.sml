Theory carryAlgebra
Ancestors
  option pair pred_set

(* The set-level version of carry composition. A partial restriction can
   reject a destination that does not exist in the earlier world. *)
Definition restrict_then_def:
  restrict_then r s c =
    case s c of NONE => NONE | SOME b => r b
End

Definition carry_fiber_def:
  carry_fiber r a = {b | r b = SOME a}
End

Definition staged_fiber_def:
  staged_fiber r s a =
    {w | r (FST w) = SOME a /\ s (SND w) = SOME (FST w)}
End

(* THE is total in HOL. Its value at NONE is immaterial: all statements
   below that use this function on a direct carry require fiber membership. *)
Definition factor_carry_def:
  factor_carry s c = (THE (s c), c)
End

Theorem carry_composition:
  BIJ (factor_carry s)
      (carry_fiber (restrict_then r s) a) (staged_fiber r s a)
Proof
  rw[BIJ_IFF_INV]
  >- (fs[carry_fiber_def, staged_fiber_def, factor_carry_def,
         restrict_then_def] >> Cases_on `s x` >> fs[]) >>
  qexists_tac `SND` >>
  simp[carry_fiber_def, staged_fiber_def, factor_carry_def,
       restrict_then_def, FORALL_PROD]
QED

Theorem carry_factor_round_trip:
  SND (factor_carry s c) = c /\
  (w IN staged_fiber r s a ==> factor_carry s (SND w) = w)
Proof
  Cases_on `w` >> simp[factor_carry_def, staged_fiber_def]
QED

(* Keeping the run as part of the point allows both restriction maps to
   depend on it. No endpoint observation is used to choose a run. *)
Theorem carry_composition_over_runs:
  BIJ (\(u,c). (u, factor_carry (s u) c))
    {(u,c) | c IN carry_fiber (restrict_then (r u) (s u)) a}
    {(u,w) | w IN staged_fiber (r u) (s u) a}
Proof
  rw[BIJ_IFF_INV, FORALL_PROD, carry_fiber_def, staged_fiber_def,
     factor_carry_def, restrict_then_def]
  >- (Cases_on `s p_1 p_2` >> fs[])
  >- (Cases_on `s p_1 p_2` >> fs[]) >>
  qexists_tac `\(u,w). (u,SND w)` >>
  simp[FORALL_PROD]
QED

Theorem restrict_then_associative:
  restrict_then (restrict_then r s) t = restrict_then r (restrict_then s t)
Proof
  rw[FUN_EQ_THM, restrict_then_def] >>
  Cases_on `t x` >> simp[]
QED

(* An observer supports a readback exactly when readback is constant on
   every observed fiber of the admissible input set. *)
Theorem observation_factorization:
  (?decode. !x. allowed x ==> decode (observe x) = result x) <=>
  (!x y. allowed x /\ allowed y /\ observe x = observe y ==>
         result x = result y)
Proof
  eq_tac >- metis_tac[] >>
  strip_tac >>
  qexists_tac `\view. result (@y. allowed y /\ observe y = view)` >>
  rw[] >>
  `allowed (@y. allowed y /\ observe y = observe x) /\
   observe (@y. allowed y /\ observe y = observe x) = observe x`
    by (CONV_TAC SELECT_CONV >> metis_tac[]) >>
  metis_tac[]
QED

Theorem observation_collision:
  allowed x /\ allowed y /\ observe x = observe y /\ result x <> result y ==>
  ~(?decode. !z. allowed z ==> decode (observe z) = result z)
Proof
  metis_tac[observation_factorization]
QED
