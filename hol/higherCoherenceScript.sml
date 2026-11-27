Theory higherCoherence
Ancestors
  higherTransport list

(* A boundary-checked derivation whose two faces are the specified terms. *)
Definition hderives_def:
  hderives dom cod l r ok c p q <=>
    hcell_ok dom cod l r ok c /\
    hface dom cod l r F c = p /\ hface dom cod l r T c = q
End

Definition hpent_long_def:
  hpent_long p q r s =
   HV (HV (HH (HAssoc p q r) (HRefl s)) (HAssoc p (HSeq q r) s))
      (HH (HRefl p) (HAssoc q r s))
End

Definition hpent_short_def:
  hpent_short p q r s =
   HV (HAssoc (HSeq p q) r s) (HAssoc p q (HSeq r s))
End

Theorem hpentagon_faces:
  hpath_ok dom cod (HSeq (HSeq (HSeq p q) r) s) ==>
    hderives dom cod l t ok (hpent_long p q r s)
      (HSeq (HSeq (HSeq p q) r) s) (HSeq p (HSeq q (HSeq r s))) /\
    hderives dom cod l t ok (hpent_short p q r s)
      (HSeq (HSeq (HSeq p q) r) s) (HSeq p (HSeq q (HSeq r s)))
Proof
  simp[hderives_def,hpent_long_def,hpent_short_def,hcell_ok_def,hface_def,
       hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Definition htri_long_def:
  htri_long dom cod p q = HV (HAssoc p (HId (hcod dom cod p)) q)
                            (HH (HRefl p) (HLUnit q))
End

Theorem htriangle_faces:
  hpath_ok dom cod (HSeq p q) ==>
   hderives dom cod l r ok (htri_long dom cod p q)
      (HSeq (HSeq p (HId (hcod dom cod p))) q) (HSeq p q) /\
   hderives dom cod l r ok (HH (HRUnit p) (HRefl q))
      (HSeq (HSeq p (HId (hcod dom cod p))) q) (HSeq p q)
Proof
  simp[hderives_def,htri_long_def,hcell_ok_def,hface_def,hpath_ok_def,
       hdom_def,hcod_def,hend_def] >> metis_tac[]
QED

Definition hstructural_def:
  hstructural (HBase s) = F /\ hstructural (HRefl p) = T /\
  hstructural (HSym c) = hstructural c /\
  hstructural (HV c d) = (hstructural c /\ hstructural d) /\
  hstructural (HH c d) = (hstructural c /\ hstructural d) /\
  hstructural (HAssoc p q r) = T /\ hstructural (HLUnit p) = T /\
  hstructural (HRUnit p) = T /\ hstructural (HCancel p) = T
End

Theorem structural_coherence_diagrams:
  hstructural (hpent_long p q r s) /\ hstructural (hpent_short p q r s) /\
  hstructural (htri_long dom cod p q) /\ hstructural (HH (HRUnit p) (HRefl q))
Proof
  simp[hstructural_def,hpent_long_def,hpent_short_def,htri_long_def]
QED

(* Two actual schedules of three exchanges. Each input cell is the
   certificate for swapping that particular pair of adjacent operations. *)
Definition hbraid_left_def:
  hbraid_left a b c ab ac bc =
    HV (HH ab (HRefl c))
      (HV (HAssoc b a c)
        (HV (HH (HRefl b) ac)
          (HV (HSym (HAssoc b c a)) (HH bc (HRefl a)))))
End

Definition hbraid_right_def:
  hbraid_right a b c ab ac bc =
    HV (HAssoc a b c)
      (HV (HH (HRefl a) bc)
        (HV (HSym (HAssoc a c b))
          (HV (HH ac (HRefl b))
            (HV (HAssoc c a b)
              (HV (HH (HRefl c) ab) (HSym (HAssoc c b a)))))))
End

Theorem three_exchange_faces:
  hdom dom cod a = t /\ hdom dom cod b = t /\ hdom dom cod c = t /\
  hcod dom cod a = t /\ hcod dom cod b = t /\ hcod dom cod c = t /\
  hpath_ok dom cod a /\ hpath_ok dom cod b /\ hpath_ok dom cod c /\
  hderives dom cod l r ok ab (HSeq a b) (HSeq b a) /\
  hderives dom cod l r ok ac (HSeq a c) (HSeq c a) /\
  hderives dom cod l r ok bc (HSeq b c) (HSeq c b) ==>
    hderives dom cod l r ok (hbraid_left a b c ab ac bc)
      (HSeq (HSeq a b) c) (HSeq (HSeq c b) a) /\
    hderives dom cod l r ok (hbraid_right a b c ab ac bc)
      (HSeq (HSeq a b) c) (HSeq (HSeq c b) a)
Proof
  strip_tac >> fs[hderives_def,hdom_def,hcod_def] >>
  simp[hderives_def,hbraid_left_def,hbraid_right_def,hcell_ok_def,
       hface_def,hpath_ok_def,hdom_def,hcod_def,hend_def]
QED

Theorem derived_exchange_transports_receipts:
  hframe fam dom cod up down /\ (!s. ok s ==> haligned fam dom cod up down (l s) (r s)) /\
  hderives dom cod l r ok turn p q ==>
  (hpathover fam dom cod up down p x y <=> hpathover fam dom cod up down q x y)
Proof
  rw[hderives_def] >> metis_tac[hcell_reindexes_pathovers]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "higherCoherence");
