Theory dynamicLogic
Ancestors
  residentDynamics dynamicReindex list pair option

(* Structural weakest preconditions over a history that may already belong
   to a screenshot. A continuation obligation is generated at a successful
   bind only. Every other outcome is checked against the supplied contract
   at the exact cut where it occurs. *)
Definition dwp_def:
  dwp H (DReturn a) e s h Q =
    Q h s (case dget e a of NONE => BadScope | SOME x => Returned x) /\
  dwp H (DTest a b) e s h Q =
    Q h s (case (dget e a,dget e b) of
       (SOME x,SOME y) => if x = y then Returned 0 else Refused 0
     | _ => BadScope) /\
  dwp H (DCall c a) e s h Q =
    (case dget e a of NONE => Q h s BadScope
     | SOME n => let (w,r) = H s c n in Q (h ++ [Performed c n r]) w (outcome_of r)) /\
  (dwp H (DAlt p q) e s h Q <=>
   dwp H p e s (h ++ [Arm F]) Q /\ dwp H q e s (h ++ [Arm T]) Q) /\
  dwp H (DBind p q) e s h Q =
    dwp H p e s h
      (λt w r. case r of Returned v => dwp H q (v::e) w t Q
                       | _ => Q t w r)
End

Triviality prefix_one:
 (h ++ [x]) ++ t = h ++ (x::t)
Proof REWRITE_TAC[GSYM APPEND_ASSOC,APPEND]
QED

Theorem dwp_exact:
 !p e s h Q. dwp H p e s h Q <=>
   !t w r. drun H p e s t w r ==> Q (h ++ t) w r
Proof
 Induct
 >- simp[dwp_def,drun_def,dexec_def]
 >- (rpt gen_tac >> simp[dwp_def,drun_def,dexec_def] >> Cases_on `dget e d0` >>
     simp[] >> Cases_on `H s d x` >> simp[])
 >- simp[dwp_def,drun_def,dexec_def]
 >- (simp[dwp_def,run_alt,prefix_one] >> metis_tac[])
 >> simp[dwp_def,run_bind] >> rpt gen_tac >> eq_tac >> strip_tac
 >- (rpt gen_tac >> strip_tac >> gvs[]
     >- (first_x_assum (qspecl_then [`t'`,`w'`,`Returned v`] mp_tac) >>
         simp[] >> metis_tac[APPEND_ASSOC])
     >> Cases_on `r` >> gvs[] >>
        qpat_x_assum `!t w r. drun H p e s t w r ==> _` drule >> simp[])
 >> rpt gen_tac >> strip_tac >> Cases_on `r` >> simp[] >>
    metis_tac[APPEND_ASSOC,TypeBase.distinct_of ``:dresult``]
QED

(* Relative completeness quantifies over HOL predicates. The actual
   predicate transformer dwp is calculated on the program syntax. *)
Theorem dwp_weakest:
  (!s. P s ==> dwp H p e s h Q) <=>
  (!s t w r. P s /\ drun H p e s t w r ==> Q (h ++ t) w r)
Proof
  simp[dwp_exact] >> metis_tac[]
QED

Theorem dwp_outcomes:
 dall H p e s Q <=> dwp H p e s [] Q
Proof simp[dall_def,dwp_exact]
QED

Theorem dwp_box:
 dbox H p e s Q <=> dwp H p e s []
    (λt w r. !v. r = Returned v ==> Q t w v)
Proof simp[dbox_def,dwp_exact] >> metis_tac[]
QED

Theorem dwp_diamond:
 ddia H p e s Q <=> ~dwp H p e s []
    (λt w r. !v. r = Returned v ==> ~Q t w v)
Proof simp[ddia_def,dwp_exact] >> metis_tac[]
QED

Theorem dwp_reindexed:
 handler_map w f k H G ==>
   (dwp G (dmap_prog f p) (MAP f env) (w s) (MAP (dmap_mark f k) h) Q <=>
    dwp H p env s h
      (λt z r. Q (MAP (dmap_mark f k) t) (w z) (dmap_result f k r)))
Proof
 strip_tac >> drule exec_reindexed >> strip_tac >>
 simp[dwp_exact,drun_def,MEM_MAP,EXISTS_PROD,dmap_run_def] >> metis_tac[]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "dynamicLogic");
