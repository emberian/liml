Theory higherTransport
Ancestors
  bool pair list

(* Paths are syntax.  Endpoints do not identify parallel paths.  Only
   the named generators in this signature are presented as reversible. *)
Datatype:
  hpath = HId 'o | HEdge 'e | HInv hpath | HSeq hpath hpath
End

Definition hend_def:
  hend dom cod b (HId a) = a /\
  hend dom cod b (HEdge e) = (if b then cod e else dom e) /\
  hend dom cod b (HInv p) = hend dom cod (~b) p /\
  hend dom cod b (HSeq p q) =
    (if b then hend dom cod T q else hend dom cod F p)
End

Definition hdom_def:
  hdom dom cod p = hend dom cod F p
End
Definition hcod_def:
  hcod dom cod p = hend dom cod T p
End

Definition hpath_ok_def:
  hpath_ok dom cod (HId a) = T /\
  hpath_ok dom cod (HEdge e) = T /\
  hpath_ok dom cod (HInv p) = hpath_ok dom cod p /\
  hpath_ok dom cod (HSeq p q) =
    (hpath_ok dom cod p /\ hpath_ok dom cod q /\ hcod dom cod p = hdom dom cod q)
End

Definition hact_def:
  hact up down b (HId a) x = x /\
  hact up down b (HEdge e) x = (if b then down e x else up e x) /\
  hact up down b (HInv p) x = hact up down (~b) p x /\
  hact up down b (HSeq p q) x =
   (if b then hact up down T p (hact up down T q x)
    else hact up down F q (hact up down F p x))
End

(* fam a is the type of admissible fiber inhabitants at object a, encoded
   as a predicate over a carrier.  Equations never constrain junk outside it. *)
Definition hframe_def:
  hframe fam dom cod up down <=>
    (!e x. fam (dom e) x ==>
       fam (cod e) (up e x) /\ down e (up e x) = x) /\
    (!e y. fam (cod e) y ==>
       fam (dom e) (down e y) /\ up e (down e y) = y)
End

Theorem hpath_action_iso:
  !p. hpath_ok dom cod p /\ hframe fam dom cod up down ==>
  !b x. fam (hend dom cod b p) x ==>
    fam (hend dom cod (~b) p) (hact up down b p x) /\
    hact up down (~b) p (hact up down b p x) = x
Proof
  Induct >> rw[hpath_ok_def,hdom_def,hcod_def] >>
  Cases_on `b` >> gvs[hact_def,hend_def,hframe_def,FORALL_BOOL] >> metis_tac[]
QED

Theorem hpath_forward_bij:
  hframe fam dom cod up down /\ hpath_ok dom cod p ==>
   (!x. fam (hdom dom cod p) x ==>
       fam (hcod dom cod p) (hact up down F p x) /\
       hact up down T p (hact up down F p x) = x) /\
   (!y. fam (hcod dom cod p) y ==>
       fam (hdom dom cod p) (hact up down T p y) /\
       hact up down F p (hact up down T p y) = y)
Proof
  rw[hdom_def,hcod_def] >> metis_tac[SIMP_RULE (srw_ss()) [FORALL_BOOL] hpath_action_iso]
QED

(* pathover witnesses that the endpoint term is transport of the source.
   Its index is a concrete base path, even when another path has the same
   endpoints. A dependent section is allowed only when it is equivariant. *)
Definition hpathover_def:
  hpathover fam dom cod up down p x y <=>
     hpath_ok dom cod p /\ fam (hdom dom cod p) x /\ hact up down F p x = y
End

Theorem hpathover_paste:
  hframe fam dom cod up down /\ hcod dom cod p = hdom dom cod q ==>
   (hpathover fam dom cod up down (HSeq p q) x z <=>
    ?y. hpathover fam dom cod up down p x y /\ hpathover fam dom cod up down q y z)
Proof
  rw[hpathover_def,hpath_ok_def,hact_def,hdom_def,hcod_def,hend_def] >>
  metis_tac[hpath_forward_bij,hdom_def,hcod_def]
QED

Theorem hpathover_reverse:
  hframe fam dom cod up down ==>
    (hpathover fam dom cod up down (HInv p) y x <=>
     hpathover fam dom cod up down p x y)
Proof
  rw[hpathover_def,hpath_ok_def,hact_def,hdom_def,hcod_def,hend_def] >>
  metis_tac[hpath_forward_bij,hdom_def,hcod_def]
QED

(* A second dimension is freely generated under these constructors.  Its
   boundary is computable from the term; the type checker rejects an
   ill-pasted diagram.  Associativity, unit, and inverse laws have explicit
   terms, rather than identifying raw syntax. *)
Datatype:
  hcell = HBase 's | HRefl (('o,'e) hpath) | HSym hcell
        | HV hcell hcell | HH hcell hcell
        | HAssoc (('o,'e) hpath) (('o,'e) hpath) (('o,'e) hpath)
        | HLUnit (('o,'e) hpath) | HRUnit (('o,'e) hpath)
        | HCancel (('o,'e) hpath)
End

Definition hface_def:
  hface dom cod lhs rhs b (HBase s) = (if b then rhs s else lhs s) /\
  hface dom cod lhs rhs b (HRefl p) = p /\
  hface dom cod lhs rhs b (HSym c) = hface dom cod lhs rhs (~b) c /\
  hface dom cod lhs rhs b (HV c d) =
     (if b then hface dom cod lhs rhs T d else hface dom cod lhs rhs F c) /\
  hface dom cod lhs rhs b (HH c d) =
     HSeq (hface dom cod lhs rhs b c) (hface dom cod lhs rhs b d) /\
  hface dom cod lhs rhs b (HAssoc p q r) =
     (if b then HSeq p (HSeq q r) else HSeq (HSeq p q) r) /\
  hface dom cod lhs rhs b (HLUnit p) =
     (if b then p else HSeq (HId (hdom dom cod p)) p) /\
  hface dom cod lhs rhs b (HRUnit p) =
     (if b then p else HSeq p (HId (hcod dom cod p))) /\
  hface dom cod lhs rhs b (HCancel p) =
     (if b then HId (hdom dom cod p) else HSeq p (HInv p))
End

Definition hparallel_def:
  hparallel dom cod p q <=>
    hpath_ok dom cod p /\ hpath_ok dom cod q /\
    hdom dom cod p = hdom dom cod q /\ hcod dom cod p = hcod dom cod q
End

Definition hcell_ok_def:
  hcell_ok dom cod lhs rhs allowed (HBase s) =
      (allowed s /\ hparallel dom cod (lhs s) (rhs s)) /\
  hcell_ok dom cod lhs rhs allowed (HRefl p) = hpath_ok dom cod p /\
  hcell_ok dom cod lhs rhs allowed (HSym c) = hcell_ok dom cod lhs rhs allowed c /\
  hcell_ok dom cod lhs rhs allowed (HV c d) =
    (hcell_ok dom cod lhs rhs allowed c /\ hcell_ok dom cod lhs rhs allowed d /\
     hface dom cod lhs rhs T c = hface dom cod lhs rhs F d) /\
  hcell_ok dom cod lhs rhs allowed (HH c d) =
    (hcell_ok dom cod lhs rhs allowed c /\ hcell_ok dom cod lhs rhs allowed d /\
     hcod dom cod (hface dom cod lhs rhs F c) = hdom dom cod (hface dom cod lhs rhs F d)) /\
  hcell_ok dom cod lhs rhs allowed (HAssoc p q r) = hpath_ok dom cod (HSeq (HSeq p q) r) /\
  hcell_ok dom cod lhs rhs allowed (HLUnit p) = hpath_ok dom cod p /\
  hcell_ok dom cod lhs rhs allowed (HRUnit p) = hpath_ok dom cod p /\
  hcell_ok dom cod lhs rhs allowed (HCancel p) = hpath_ok dom cod p
End

Theorem hcell_parallel:
  !c. hcell_ok dom cod lhs rhs allowed c ==>
    hparallel dom cod (hface dom cod lhs rhs F c) (hface dom cod lhs rhs T c)
Proof
  Induct >> rw[hcell_ok_def,hface_def,hparallel_def,hpath_ok_def,hdom_def,hcod_def,hend_def] >>
  gvs[hparallel_def,hdom_def,hcod_def]
QED

Definition haligned_def:
  haligned fam dom cod up down p q <=>
    !x. fam (hdom dom cod p) x ==> hact up down F p x = hact up down F q x
End

Theorem hcell_sound:
  !c. hframe fam dom cod up down /\ hcell_ok dom cod lhs rhs allowed c /\
      (!s. allowed s ==> haligned fam dom cod up down (lhs s) (rhs s)) ==>
    haligned fam dom cod up down (hface dom cod lhs rhs F c) (hface dom cod lhs rhs T c)
Proof
  Induct >> rw[hcell_ok_def,hface_def,haligned_def,hact_def,hdom_def,hcod_def,hend_def] >>
  fs[haligned_def,hdom_def,hcod_def] >>
  metis_tac[hcell_parallel,hparallel_def,hpath_forward_bij,hdom_def,hcod_def]
QED

Theorem hcell_reindexes_pathovers:
  hframe fam dom cod up down /\ hcell_ok dom cod l r ok c /\
  (!s. ok s ==> haligned fam dom cod up down (l s) (r s)) ==>
  (hpathover fam dom cod up down (hface dom cod l r F c) x y <=>
   hpathover fam dom cod up down (hface dom cod l r T c) x y)
Proof
  rw[hpathover_def] >> metis_tac[hcell_parallel,hparallel_def,hcell_sound,haligned_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "higherTransport");
