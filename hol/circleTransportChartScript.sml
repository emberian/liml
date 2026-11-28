Theory circleTransportChart
Ancestors circleTransportObservation circleTransportPeriods circleTransport integer gcd list
Libs Cooper

(* A chart is a map of integer coordinates. Both sides of this square
   execute the given tape in their own fiber. The chart need not preserve
   the orientation, and no invertibility assumption is imposed. *)
Definition ctc_square_def:
  ctc_square g h path (f:int -> int) <=>
    !a b. f (ct_value a) = ct_value b ==>
      f (ct_value (ct_act g path a)) = ct_value (ct_act h path b)
End

Theorem ctc_square_equation:
  ctc_square g h p f <=> !x. f (x + cto_delta g p) = f x + cto_delta h p
Proof
  pure_rewrite_tac[ctc_square_def,cto_delta_def,ct_act_value] >>
  eq_tac >> strip_tac
  >- (gen_tac >>
      `?a. ct_value a = x` by simp[ct_value_onto] >>
      `?b. ct_value b = f x` by simp[ct_value_onto] >>
      first_x_assum (qspecl_then [`a`,`b`] mp_tac) >> simp[]) >>
  rpt strip_tac >> asm_rewrite_tac[]
QED

(* Subtract the identity chart when the orientations agree; adding it
   measures the deviation from a reflection when they disagree. *)
Definition ctc_defect_def:
  ctc_defect g h f (x:int) = if g = h then f x - x else f x + x
End

Triviality ctc_shift_arithmetic:
  (u - (x + k) = v - x <=> (u:int) = v + k) /\
  (u + (x + k) = v + x <=> u = v + -k)
Proof Cooper.COOPER_TAC
QED

Theorem ctc_square_exact:
  ctc_square g h p f <=> cto_period (ctc_defect g h f) (cto_delta g p)
Proof
  Cases_on `g` >> Cases_on `h` >>
  simp[ctc_square_equation,cto_period_def,ctc_defect_def,cto_delta_def,ctc_shift_arithmetic]
QED

Theorem ctc_chart_compose:
  ctc_square g h p f /\ ctc_square h k p j ==> ctc_square g k p (j o f)
Proof simp[ctc_square_equation]
QED

Theorem ctc_path_compose:
  ctc_square g h p f /\ ctc_square g h q f ==> ctc_square g h (p ++ q) f
Proof simp[ctc_square_def,ct_act_append] >> metis_tac[]
QED

Triviality ctc_period_integral_shift:
  cto_period P k ==> !n:int. !x. P (x+n*k) = P x
Proof metis_tac[cto_period_multiple,cto_period_def]
QED

Theorem ctc_period_residue:
  k <> 0 ==> (cto_period P k <=> !x:int. P x = P (x % k))
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (gen_tac >>
      drule ctc_period_integral_shift >>
      disch_then (qspecl_then [`x/k`,`x%k`] mp_tac) >>
      drule INT_DIVISION >> disch_then (qspec_then `x` (assume_tac o CONJUNCT1)) >>
      disch_tac >>
      metis_tac[Q.SPECL [`x/k*k`,`x%k`] INT_ADD_COMM]) >>
  pure_rewrite_tac[cto_period_def] >> gen_tac >>
  qpat_x_assum `!y. _` (fn th =>
    mp_tac (Q.SPEC `x+k` th) >> mp_tac (Q.SPEC `x` th)) >>
  `(k + x) % k = x % k` by
    (mp_tac (Q.INST [`q` |-> `1`,`r` |-> `x`] INT_MOD_ADD_MULTIPLES) >>
     asm_simp_tac bool_ss [INT_MUL_LID]) >>
  metis_tac[Q.SPECL [`x`,`k`] INT_ADD_COMM]
QED

(* For a nonzero winding, a chart is determined by one defect value per
   residue of its signed step. There is no restriction at zero winding. *)
Theorem ctc_residue_charts:
  cto_delta g p <> 0 ==>
  (ctc_square g h p f <=>
   !x. ctc_defect g h f x = ctc_defect g h f (x % cto_delta g p))
Proof simp[ctc_square_exact,ctc_period_residue]
QED

Theorem ctc_finite_chart:
  EVERY (\p. ctc_square g h p f) paths <=>
  cto_period (ctc_defect g h f) (&(FOLDR gcd 0 (MAP Num (MAP (cto_delta g) paths))))
Proof simp[GSYM cto_period_finite_gcd,EVERY_MAP,EVERY_MEM,ctc_square_exact]
QED

Theorem ctc_zero_charts:
  ct_degree p = CPos 0 ==> ctc_square g h p f
Proof Cases_on `g` >> simp[ctc_square_exact,cto_delta_def,ct_value_def]
QED

Theorem ctc_unit_period:
  cto_period P 1 <=> !x:int. P x = P 0
Proof simp[ctc_period_residue,INT_MOD_1]
QED

Triviality ctc_offset_arithmetic:
  ((a:int) - x = b <=> a = x + b) /\ (a + x = b <=> a = b - x)
Proof Cooper.COOPER_TAC
QED

(* Supply a separate offset for each residue. Only values at represented
   residues matter, so the input function is allowed to be total on int. *)
Definition ctc_from_offsets_def:
  ctc_from_offsets g h k offsets (x:int) =
    if g = h then x + offsets (x % k) else offsets (x % k) - x
End

Triviality ctc_from_offsets_defect:
  ctc_defect g h (ctc_from_offsets g h k offsets) x = offsets (x % k)
Proof
  Cases_on `g = h` >> simp[ctc_from_offsets_def,ctc_defect_def,ctc_offset_arithmetic]
QED

Theorem ctc_offset_charts:
  cto_delta g p <> 0 ==>
  (ctc_square g h p (ctc_from_offsets g h (cto_delta g p) offsets) /\
   (ctc_square g h p f <=>
      f = ctc_from_offsets g h (cto_delta g p) (ctc_defect g h f)))
Proof
  strip_tac >> conj_tac
  >- simp[ctc_residue_charts,ctc_from_offsets_defect] >>
  simp[ctc_residue_charts,FUN_EQ_THM] >> Cases_on `g = h` >>
  simp[ctc_from_offsets_def,ctc_defect_def,ctc_offset_arithmetic]
QED

Triviality ctc_normal_chart:
  (!x. ctc_defect g h f x = ctc_defect g h f 0) <=>
  !x. f x = (if g = h then x + f 0 else f 0 - x)
Proof
  Cases_on `g = h` >> simp[ctc_defect_def,ctc_offset_arithmetic]
QED

(* One positive turn already forces the entire chart. On an oriented
   fiber it is a translation. Across opposite orientations it is a
   reflection followed by translation. The image of zero fixes the offset. *)
Theorem ctc_one_winding:
  ct_degree p = CPos 1 ==>
  (ctc_square g h p f <=>
   !x. f x = (if g = h then x + f 0 else f 0 - x))
Proof
  strip_tac >> Cases_on `g` >>
  simp[ctc_square_exact,cto_delta_def,ct_value_def,cto_period_neg,
       ctc_unit_period,ctc_normal_chart]
QED

Theorem ctc_global_charts:
  (!p. ctc_square g h p f) <=>
  !x. f x = (if g = h then x + f 0 else f 0 - x)
Proof
  eq_tac >- (
    strip_tac >>
    `ct_degree [CPos 1] = CPos 1` by simp[ct_degree_def,ct_add_def] >>
    metis_tac[ctc_one_winding]) >>
  simp[GSYM ctc_normal_chart,ctc_square_exact,cto_period_def] >> metis_tac[]
QED
