Theory dynamicPolicyRefoliation
Ancestors scopedInteractionDescent fiberEvidence combin pair

(* A link names the precise pair of eligible histories to preserve.
   Either projection may be partial, and a new history can have several
   predecessors. All decisions outside the linked observations remain free. *)
Definition dpr_keeps_def:
  dpr_keeps link old fresh p q <=>
    !x y. link x y ==> q (fresh y) = p (old x)
End

Theorem dpr_one_policy:
  (?q. dpr_keeps link old fresh p q) <=>
  !x y u v. link x y /\ link u v /\ fresh y = fresh v ==> p (old x) = p (old u)
Proof
  `(sid_descends (λ(x,y). link x y) (λ(x,y). fresh y) (λ(x,y). p (old x)) <=>
      ?q. !z. (λ(x,y). link x y) z ==>
          q ((λ(x,y). fresh y) z) = (λ(x,y). p (old x)) z)` by metis_tac[sid_factor] >>
  fs[FORALL_PROD,sid_descends_def,dpr_keeps_def] >> metis_tac[]
QED

(* A specified readback is uniform for all Boolean clients exactly when
   it recovers the old observation at each link. Singleton tests suffice. *)
Theorem dpr_given_readback:
  (!p:'a -> bool. dpr_keeps link old fresh p (p o back)) <=>
  !x y. link x y ==> back (fresh y) = old x
Proof
  simp[dpr_keeps_def,combinTheory.o_DEF] >> eq_tac >> rpt strip_tac
  >- (qpat_x_assum `!p. _` (qspecl_then [`λa. a = old x`,`x`,`y`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem dpr_all_controls:
  (!p:'a -> bool. ?q. dpr_keeps link old fresh p q) <=>
  !x y u v. link x y /\ link u v /\ fresh y = fresh v ==> old x = old u
Proof
  rewrite_tac[dpr_one_policy] >> eq_tac >> rpt strip_tac
  >- (qpat_x_assum `!p. _` (qspecl_then [`λa. a = old x`,`x`,`y`,`u`,`v`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

Theorem dpr_common_readback:
  (!p:'a -> bool. ?q. dpr_keeps link old fresh p q) <=>
  ?back. !p:'a -> bool. dpr_keeps link old fresh p (p o back)
Proof
  simp[dpr_all_controls,dpr_given_readback] >>
  `(?q. dpr_keeps link old fresh I q) <=>
   !x y u v. link x y /\ link u v /\ fresh y = fresh v ==> I (old x) = I (old u)`
    by metis_tac[dpr_one_policy] >> fs[dpr_keeps_def]
QED

Theorem dpr_specified_lift:
  (!p:'a -> bool. ?q. dpr_keeps (λx y. Y y /\ x = lift y) old fresh p q) <=>
  !y v. Y y /\ Y v /\ fresh y = fresh v ==> old (lift y) = old (lift v)
Proof simp[dpr_all_controls] >> metis_tac[]
QED

(* A resident can keep the linked decisions and still have to repair
   unpinned classes. Several new histories in one class need a common
   admissible action there, including when their individual menus overlap
   pairwise but have empty intersection. *)
Theorem dpr_repair_classes:
  (?q. dpr_keeps link old fresh p q /\ (!y. live y ==> accepts y (q (fresh y)))) <=>
  !obs. ?w. witness_at (λ(x,y). link x y) (λ(x,y). fresh y) (λ(x,y). p (old x))
                         live fresh accepts obs w
Proof
  PURE_REWRITE_TAC[GSYM observer_section_repair] >>
  simp[dpr_keeps_def,FORALL_PROD]
QED

Theorem dpr_repair_exact:
  (?q. dpr_keeps link old fresh p q /\ (!y. live y ==> accepts y (q (fresh y)))) <=>
    (!x y u v. link x y /\ link u v /\ fresh y = fresh v ==> p (old x) = p (old u)) /\
    (!x y v. link x y /\ live v /\ fresh y = fresh v ==> accepts v (p (old x))) /\
    (!obs. (~?x y. link x y /\ fresh y = obs) ==>
            ?w. !v. live v /\ fresh v = obs ==> accepts v w)
Proof
  simp[dpr_repair_classes,local_witness_repair,FORALL_PROD,EXISTS_PROD] >> metis_tac[]
QED

Theorem dpr_keeps_composes:
  dpr_keeps first a b p q /\ dpr_keeps second b c q r ==>
  dpr_keeps (λx z. ?y. first x y /\ second y z) a c p r
Proof simp[dpr_keeps_def] >> metis_tac[]
QED

Theorem dpr_controls_compose:
  (!p:'a -> bool. ?q. dpr_keeps first a b p q) /\
  (!q:'b -> bool. ?r. dpr_keeps second b c q r) ==>
  !p:'a -> bool. ?r. dpr_keeps (λx z. ?y. first x y /\ second y z) a c p r
Proof metis_tac[dpr_keeps_composes]
QED
