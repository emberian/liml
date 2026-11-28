Theory presentedClockGeneratedRows
Ancestors presentedClockPermutation presentedClockObservation chartSafetyArena
          list rich_list arithmetic

(* Construct physical rows from a finite signed action. The checker
   computes the inverse from the positive row; it agrees with the
   supplied backward action whenever the two cancel on the roster. *)
Definition pwt_rows_def:
  pwt_rows n k act = GENLIST (λj. GENLIST (act T j) n) k
End
Theorem pwt_length[simp]:
  LENGTH (pwt_rows n k act) = k
Proof simp[pwt_rows_def]
QED
Definition pwt_inverse_def:
  pwt_inverse n k act <=>
  !p j x. j < k /\ x < n ==> act p j x < n /\ act (~p) j (act p j x) = x
End
Triviality pwt_perm:
  (!x. x < N ==> pos x < N /\ neg (pos x) = x) /\
  (!x. x < N ==> neg x < N /\ pos (neg x) = x) ==>
  cg_perm_ok N N (GENLIST pos N)
Proof
  simp[cg_perm_ok_def,ALL_DISTINCT_GENLIST,EVERY_MEM,MEM_GENLIST,MEM_COUNT_LIST] >>
  metis_tac[]
QED
Theorem pwt_actions:
  pwt_inverse n k act ==> pcw_actions n (pwt_rows n k act)
Proof
  strip_tac >> asm_simp_tac bool_ss [pcw_actions_def,pwt_rows_def,EVERY_EL,LENGTH_GENLIST,EL_GENLIST] >>
  qx_gen_tac `j` >> strip_tac >> irule pwt_perm >> qexists_tac `act F j` >>
  fs[pwt_inverse_def] >> rpt strip_tac >>
  qpat_x_assum `!p j x. _` (fn th =>
    mp_tac (Q.SPECL [`T`,`j`,`x`] th) >> mp_tac (Q.SPECL [`F`,`j`,`x`] th)) >>
  asm_simp_tac bool_ss []
QED
Theorem pwt_forward:
  j < k /\ x < n ==> pcw_forward (pwt_rows n k act) j x = act T j x
Proof simp[pwt_rows_def,pcw_forward_def,oEL_THM,EL_GENLIST]
QED
Theorem pwt_letter:
  pwt_inverse n k act /\ j < k /\ x < n ==>
  pco_letter (pcw_forward (pwt_rows n k act)) (pcw_backward (pwt_rows n k act)) (p,j) x = act p j x
Proof
  strip_tac >> Cases_on `p` >> simp[pco_letter_def,pwt_forward] >>
  `pcw_actions n (pwt_rows n k act)` by metis_tac[pwt_actions] >>
  `j < LENGTH (pwt_rows n k act)` by simp[pwt_rows_def] >>
  `act F j x < n /\ act T j (act F j x) = x` by
    (fs[pwt_inverse_def] >> first_x_assum (qspecl_then [`F`,`j`,`x`] mp_tac) >> simp[]) >>
  metis_tac[pwt_forward,pcw_actions_wf]
QED
