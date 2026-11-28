Theory interactionFieldCapacity
Ancestors arithmetic option pred_set pair

(* Each accepted input may encode an entire history. After consumption the
   common future is run using the residual PC and a fixed observer, which
   may close over the same cut on all inputs. NONE is a failed admission. *)
Definition ifc_realises_def:
  ifc_realises k sample encode read spec <=>
     !x. x IN sample ==> ?pc:num. encode x = SOME pc /\ pc < k /\
                           !e. read pc e = spec x e
End

Definition ifc_separates_def:
  ifc_separates sample spec <=>
   !x y. x IN sample /\ y IN sample /\ x <> y ==> ?e. spec x e <> spec y e
End

Theorem ifc_profile_bound:
  ifc_realises k sample encode read spec ==>
  FINITE (IMAGE spec sample) /\ CARD (IMAGE spec sample) <= k
Proof
  rw[ifc_realises_def] >>
  ‘IMAGE spec sample SUBSET IMAGE read (count k)’
    by (simp[SUBSET_DEF,IN_IMAGE] >> metis_tac[FUN_EQ_THM]) >>
  ‘FINITE (IMAGE read (count k))’ by simp[] >>
  ‘CARD (IMAGE read (count k)) <= CARD (count k)’ by simp[CARD_IMAGE] >>
  metis_tac[SUBSET_FINITE,CARD_SUBSET,CARD_COUNT,LESS_EQ_TRANS]
QED

Theorem ifc_separator_bound:
  ifc_realises k sample encode read spec /\ ifc_separates sample spec ==>
  FINITE sample /\ CARD sample <= k
Proof
  strip_tac >>
  ‘INJ (λx. THE (encode x)) sample (count k)’
   by (fs[ifc_realises_def,ifc_separates_def,INJ_DEF] >> metis_tac[THE_DEF]) >>
  metis_tac[FINITE_INJ,INJ_CARD,FINITE_COUNT,CARD_COUNT]
QED

(* This converse is an existence theorem. Its enumeration and Hilbert choice
   describe the optimal number of distinguishable PCs without asserting that
   arbitrary observational equivalence has an executable decision procedure. *)
Theorem ifc_capacity_exact:
  (?encode read. ifc_realises k sample encode read spec) <=>
  FINITE (IMAGE spec sample) /\ CARD (IMAGE spec sample) <= k
Proof
  eq_tac >- metis_tac[ifc_profile_bound] >>
  strip_tac >>
  ‘?read n. BIJ read (count n) (IMAGE spec sample)’ by metis_tac[FINITE_BIJ_COUNT] >>
  ‘n = CARD (IMAGE spec sample)’ by metis_tac[FINITE_BIJ_CARD,CARD_COUNT,FINITE_COUNT] >>
  ‘!x. x IN sample ==> ?i. i < k /\ read i = spec x’ by
    (fs[BIJ_DEF,SURJ_DEF,IN_IMAGE] >> metis_tac[LESS_LESS_EQ_TRANS]) >>
  qexistsl_tac [‘λx. SOME (@i. i < k /\ read i = spec x)’,‘read’] >>
  rw[ifc_realises_def] >>
  SELECT_ELIM_TAC >> metis_tac[]
QED

(* A diagnostic need inspect only the first k+1 distinct responses. At
   least one is refused, is out of range, or gives a wrong future answer. *)
Theorem ifc_bounded_failure:
  ifc_separates (count (SUC k)) spec ==>
  ?x. x <= k /\
    (case encode x of NONE => T | SOME pc =>
       k <= pc \/ ?e. read pc e <> spec x e)
Proof
  strip_tac >>
  ‘~ifc_realises k (count (SUC k)) encode read spec’ by
    (strip_tac >> drule_all ifc_separator_bound >> simp[]) >>
  fs[ifc_realises_def] >> qexists_tac ‘x’ >>
  Cases_on ‘encode x’ >> gvs[NOT_LESS] >> metis_tac[NOT_LESS,LESS_EQ_IFF_LESS_SUC]
QED

Theorem ifc_bounded_collision:
  (!x:num. x <= k ==> ?pc. encode x = SOME pc /\ pc < k) ==>
  ?x y pc. x < y /\ y <= k /\ pc < k /\ encode x = SOME pc /\ encode y = SOME pc
Proof
  strip_tac >>
  ‘~INJ (λx. THE (encode x)) (count (SUC k)) (count k)’
    by (irule PHP >> simp[]) >>
  ‘!x. x < SUC k ==> THE (encode x) < k’
    by metis_tac[THE_DEF,LESS_EQ_IFF_LESS_SUC] >>
  gvs[INJ_DEF] >> rename1 ‘x <> y’ >>
  ‘x <= k /\ y <= k’ by decide_tac >>
  ‘?p. encode x = SOME p /\ p < k’ by metis_tac[] >>
  ‘?q. encode y = SOME q /\ q < k’ by metis_tac[] >>
  ‘x < y \/ y < x’ by decide_tac >> gvs[] >> metis_tac[]
QED

Theorem ifc_collision_experiment:
  ifc_separates (count (SUC k)) spec /\
  (!x:num. x <= k ==> ?pc. encode x = SOME pc /\ pc < k) ==>
  ?x y pc e. x < y /\ y <= k /\ pc < k /\
    encode x = SOME pc /\ encode y = SOME pc /\ spec x e <> spec y e
Proof
  strip_tac >> drule ifc_bounded_collision >> strip_tac >>
  qexistsl_tac [‘x’,‘y’,‘pc’] >> simp[] >>
  ‘x < SUC k /\ y < SUC k /\ x <> y’ by decide_tac >>
  fs[ifc_separates_def] >> metis_tac[]
QED

Theorem ifc_next_offer_failure:
  (!x y. x <= k /\ y <= k /\ want x = want y ==> x = y) ==>
  ?x. x <= k /\
      (case encode x of NONE => T | SOME pc => k <= pc \/ observe pc <> want x)
Proof
  strip_tac >>
  ‘ifc_separates (count (SUC k)) (λx (z:bool). want x)’
    by (simp[ifc_separates_def] >> metis_tac[LESS_EQ_IFF_LESS_SUC]) >>
  drule ifc_bounded_failure >>
  disch_then (qspecl_then [‘λpc (z:bool). observe pc’,‘encode’] mp_tac) >> simp[]
QED
