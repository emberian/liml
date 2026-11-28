Theory replyProtocolDepth
Ancestors replyProtocolObservation replyProtocolCut replyProtocol list arithmetic

Definition rpd_depth_def[simp]:
  rpd_depth (RPReturn A t) = 0 /\
  rpd_depth (RPRead A p) = SUC (rpd_depth p) /\
  rpd_depth (RPIf a b p q) = MAX (rpd_depth p) (rpd_depth q)
End

Theorem rpd_peek_decreases:
  !p vs A q ds. rp_peek p vs = (RPField A q,ds) ==> rpd_depth q < rpd_depth p
Proof
  Induct >> simp[rp_peek_def,AllCaseEqs()] >> rpt gen_tac >>
  rw[] >> pairarg_tac >> gvs[] >> res_tac >> decide_tac
QED

Theorem rpd_step_decreases:
  rp_step (p,vs) x = SOME ((q,ws),ds) ==> rpd_depth q < rpd_depth p
Proof
  simp[rp_step_def,AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
  metis_tac[rpd_peek_decreases]
QED

Theorem rpd_remainder:
  !xs p vs q ws ds. rp_walk (p,vs) xs = SOME ((q,ws),ds) ==>
    LENGTH xs + rpd_depth q <= rpd_depth p
Proof
  Induct >- (simp[rp_walk_def] >> rw[] >> simp[]) >>
  rpt gen_tac >> simp[rp_walk_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  PairCases_on `mid` >> imp_res_tac rpd_step_decreases >> res_tac >> decide_tac
QED

Theorem rpd_overrun:
  rpd_depth p < LENGTH xs ==> rpo_describe G vs p xs = NONE
Proof
  strip_tac >> Cases_on `rp_walk (p,vs) xs` >- simp[rpo_describe_def] >>
  PairCases_on `x` >> imp_res_tac rpd_remainder >>
  metis_tac[DECIDE ``a < b ==> ~(b + k <= a)``]
QED

(* The observer can choose every natural as a field. A finite syntax gives an
   exact finite bound on the number of fields one needs to quantify over. *)
Theorem rpd_compare:
  (!xs. rpo_describe G vs p xs = rpo_describe H ws q xs) <=>
  (!xs. LENGTH xs <= MAX (rpd_depth p) (rpd_depth q) ==>
        rpo_describe G vs p xs = rpo_describe H ws q xs)
Proof
  eq_tac >- metis_tac[] >> strip_tac >> gen_tac >>
  Cases_on `LENGTH xs <= MAX (rpd_depth p) (rpd_depth q)` >- metis_tac[] >>
  `rpd_depth p < LENGTH xs /\ rpd_depth q < LENGTH xs` by
    (fs[arithmeticTheory.MAX_DEF] >> BasicProvers.every_case_tac >> gvs[] >> decide_tac) >>
  simp[rpd_overrun]
QED

Definition rpd_all_def:
  rpd_all 0 P xs = P xs /\
  rpd_all (SUC n) P xs = (P xs /\ !x:num. rpd_all n P (xs ++ [x]))
End

Theorem rpd_all_exact:
  !n P xs. rpd_all n P xs <=> !more. LENGTH more <= n ==> P (xs ++ more)
Proof
  Induct >> simp[rpd_all_def] >> rpt gen_tac >> eq_tac >> strip_tac
  >- (Cases >> simp[] >> metis_tac[APPEND_ASSOC,APPEND])
  >> conj_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> first_x_assum (qspec_then `x::more` mp_tac) >>
  simp[GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Theorem rpd_reduce_comparison:
  (!xs fs. rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs) =
           rpo_screen (REVERSE xs ++ ws) (rp_inspect H ws q xs fs)) <=>
  rpd_all (MAX (rpd_depth p) (rpd_depth q))
    (λxs. rpo_describe G vs p xs = rpo_describe H ws q xs) []
Proof
  simp[rpd_all_exact,rpo_fully_abstract_at_prefix] >>
  irule (SIMP_RULE (srw_ss()) [] rpd_compare)
QED
