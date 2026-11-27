Theory higherEquations
Ancestors
  higherCoherence higherTransport

(* Propositional equality of path expressions is inhabitedness of the cell
   type. The cell language remains available when a program consumes its
   chosen derivation. *)
Definition hrel_def:
  hrel d e l r s p q <=> ?c. hderives d e l r s c p q
End

Theorem hrel_typed:
  hrel d e l r s p q ==> hparallel d e p q
Proof
  rw[hrel_def,hderives_def] >> metis_tac[hcell_parallel]
QED

Theorem hrel_id:
  hpath_ok d e p ==> hrel d e l r s p p
Proof
  rw[hrel_def] >> qexists_tac `HRefl p` >> simp[hderives_def,hcell_ok_def,hface_def]
QED

Theorem hrel_sym:
  hrel d e l r s p q ==> hrel d e l r s q p
Proof
  rw[hrel_def,hderives_def] >> qexists_tac `HSym c` >> simp[hcell_ok_def,hface_def]
QED

Theorem hrel_trans:
  hrel d e l r s p q /\ hrel d e l r s q v ==> hrel d e l r s p v
Proof
  simp[hrel_def,hderives_def] >> rpt strip_tac >> qexists_tac `HV c c'` >>
  simp[hcell_ok_def,hface_def]
QED

Theorem hrel_horizontal:
  hrel d e l r s p u /\ hrel d e l r s q v /\ hcod d e p = hdom d e q ==>
   hrel d e l r s (HSeq p q) (HSeq u v)
Proof
  simp[hrel_def,hderives_def] >> rpt strip_tac >> qexists_tac `HH c c'` >>
  simp[hcell_ok_def,hface_def]
QED

Theorem hrel_assoc:
  hpath_ok d e (HSeq (HSeq p q) t) ==>
   hrel d e l r s (HSeq (HSeq p q) t) (HSeq p (HSeq q t))
Proof
  rw[hrel_def] >> qexists_tac `HAssoc p q t` >> simp[hderives_def,hcell_ok_def,hface_def]
QED

Theorem hrel_lunit:
  hpath_ok d e p ==> hrel d e l r s (HSeq (HId (hdom d e p)) p) p
Proof
  rw[hrel_def] >> qexists_tac `HLUnit p` >> simp[hderives_def,hcell_ok_def,hface_def]
QED

Theorem hrel_runit:
  hpath_ok d e p ==> hrel d e l r s (HSeq p (HId (hcod d e p))) p
Proof
  rw[hrel_def] >> qexists_tac `HRUnit p` >> simp[hderives_def,hcell_ok_def,hface_def]
QED

Theorem hrel_rcancel:
  hpath_ok d e p ==> hrel d e l r s (HSeq p (HInv p)) (HId (hdom d e p))
Proof
  rw[hrel_def] >> qexists_tac `HCancel p` >> simp[hderives_def,hcell_ok_def,hface_def]
QED

(* If p;q and q;t are identity paths, whiskering these identities and
   reassociating gives an actual cell p ⇒ t. Here are its five pastes. *)
Definition neighboring_inverses_def:
  neighboring_inverses p q t pq qt =
   HV (HSym (HRUnit p))
     (HV (HH (HRefl p) (HSym qt))
       (HV (HSym (HAssoc p q t))
         (HV (HH pq (HRefl t)) (HLUnit t))))
End

Theorem neighboring_inverses_types:
  hpath_ok d e p /\ hpath_ok d e q /\ hpath_ok d e t /\
  hcod d e p = hdom d e q /\ hcod d e q = hdom d e t /\
  hdom d e p = hdom d e t /\
  hderives d e l r s pq (HSeq p q) (HId (hdom d e p)) /\
  hderives d e l r s qt (HSeq q t) (HId (hdom d e q)) ==>
    hderives d e l r s (neighboring_inverses p q t pq qt) p t
Proof
  strip_tac >> fs[hderives_def,hdom_def,hcod_def] >>
  simp[neighboring_inverses_def,hderives_def,hcell_ok_def,hface_def,hpath_ok_def,
       hdom_def,hcod_def,hend_def]
QED

Definition hdouble_def:
  hdouble p =
    neighboring_inverses p (HInv p) (HInv (HInv p)) (HCancel p) (HCancel (HInv p))
End

Theorem hdouble_types:
  hpath_ok d e p ==> hderives d e l r s (hdouble p) p (HInv (HInv p))
Proof
  strip_tac >> simp[hdouble_def] >> irule neighboring_inverses_types >>
  simp[hderives_def,hcell_ok_def,hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Definition hleft_cancel_def:
  hleft_cancel p = HV (HH (HRefl (HInv p)) (hdouble p)) (HCancel (HInv p))
End

Theorem hleft_cancel_types:
  hpath_ok d e p ==> hderives d e l r s (hleft_cancel p)
    (HSeq (HInv p) p) (HId (hcod d e p))
Proof
  strip_tac >>
  `hderives d e l r s (hdouble p) p (HInv (HInv p))` by simp[hdouble_types] >>
  fs[hderives_def,hleft_cancel_def,hcell_ok_def,hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Definition hcell_inverse_def:
  hcell_inverse p q c =
    neighboring_inverses (HInv p) p (HInv q) (hleft_cancel p)
       (HV (HH c (HRefl (HInv q))) (HCancel q))
End

Theorem inverse_is_congruence:
  hderives d e l r s c p q ==>
    hderives d e l r s (hcell_inverse p q c) (HInv p) (HInv q)
Proof
  strip_tac >>
  `hparallel d e p q` by metis_tac[hrel_typed,hrel_def] >>
  fs[hparallel_def] >>
  `hderives d e l r s (hleft_cancel p) (HSeq (HInv p) p) (HId (hcod d e p))`
    by simp[hleft_cancel_types] >>
  simp[hcell_inverse_def] >> irule neighboring_inverses_types >>
  fs[hderives_def,hcell_ok_def,hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Theorem path_groupoid_at_derivability:
  hpath_ok d e p ==>
   hrel d e l r s (HSeq p (HInv p)) (HId (hdom d e p)) /\
   hrel d e l r s (HSeq (HInv p) p) (HId (hcod d e p)) /\
   hrel d e l r s p (HInv (HInv p)) /\
   (!q. hrel d e l r s p q ==> hrel d e l r s (HInv p) (HInv q))
Proof
  strip_tac >> simp[hrel_rcancel] >>
  metis_tac[hrel_def,hleft_cancel_types,hdouble_types,inverse_is_congruence]
QED


Definition hcancel_pasted_def:
  hcancel_pasted a b =
    HV (HAssoc a b (HSeq (HInv b) (HInv a)))
      (HV (HH (HRefl a) (HSym (HAssoc b (HInv b) (HInv a))))
        (HV (HH (HRefl a) (HH (HCancel b) (HRefl (HInv a))))
          (HV (HH (HRefl a) (HLUnit (HInv a))) (HCancel a))))
End

Theorem hcancel_pasted_types:
  hpath_ok d e (HSeq a b) ==>
    hderives d e l r s (hcancel_pasted a b)
      (HSeq (HSeq a b) (HSeq (HInv b) (HInv a))) (HId (hdom d e a))
Proof
  simp[hcancel_pasted_def,hderives_def,hpath_ok_def,hcell_ok_def,hface_def,
       hdom_def,hcod_def,hend_def] >> metis_tac[]
QED

Theorem inverse_reverses_composition:
  hpath_ok d e (HSeq a b) ==>
    hrel d e l r s (HInv (HSeq a b)) (HSeq (HInv b) (HInv a))
Proof
  strip_tac >> simp[hrel_def] >>
  qexists_tac `neighboring_inverses (HInv (HSeq a b)) (HSeq a b)
                        (HSeq (HInv b) (HInv a)) (hleft_cancel (HSeq a b))
                        (hcancel_pasted a b)` >>
  irule neighboring_inverses_types >>
  `hderives d e l r s (hleft_cancel (HSeq a b))
       (HSeq (HInv (HSeq a b)) (HSeq a b)) (HId (hcod d e (HSeq a b)))`
    by simp[hleft_cancel_types] >>
  `hderives d e l r s (hcancel_pasted a b)
       (HSeq (HSeq a b) (HSeq (HInv b) (HInv a))) (HId (hdom d e a))`
    by simp[hcancel_pasted_types] >>
  gvs[hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Theorem inverse_reflexivity:
  hrel d e l r s (HInv (HId a)) (HId a)
Proof
  simp[hrel_def] >>
  qexists_tac `HV (HSym (HLUnit (HInv (HId a)))) (HCancel (HId a))` >>
  simp[hderives_def,hcell_ok_def,hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "higherEquations");
