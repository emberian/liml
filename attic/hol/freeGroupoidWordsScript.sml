Theory freeGroupoidWords
Ancestors
  higherTransport list pair

(* Cancellation of adjacent inverse letters is the entire equational
   presentation here. A signature with additional generating squares has
   a different word problem. Each letter retains its edge identity. *)
Definition wflip_def:
  wflip ((e,b):'e # bool) = (e,~b)
End

Theorem wflip_involutive[simp]:
  wflip (wflip a) = a
Proof
  Cases_on `a` >> simp[wflip_def]
QED

Definition wpush_def:
  wpush a [] = [a] /\
  wpush a (h::t) = if h = wflip a then t else a::h::t
End

Definition wnorm_def:
  wnorm [] = [] /\
  wnorm (a::t) = wpush a (wnorm t)
End

Definition wreduced_def:
  wreduced [] = T /\
  wreduced (a::t) = (wreduced t /\ !u. t <> wflip a :: u)
End

Theorem wpush_reduced:
  !w. wreduced w ==> wreduced (wpush a w)
Proof
  Cases >> simp[wpush_def,wreduced_def] >> rw[] >> fs[wreduced_def]
QED

Theorem wnorm_reduced[simp]:
  !w. wreduced (wnorm w)
Proof
  Induct >> simp[wnorm_def,wreduced_def,wpush_reduced]
QED

Theorem wpush_undo:
  !w. wreduced w ==> wpush a (wpush (wflip a) w) = w
Proof
  Cases >> simp[wpush_def,wreduced_def] >>
  rw[] >> gvs[wpush_def] >> Cases_on `t` >> gvs[wpush_def]
QED

Inductive wsame:
  (!p. wsame p p) /\
  (!p q. wsame p q ==> wsame q p) /\
  (!p q r. wsame p q /\ wsame q r ==> wsame p r) /\
  (!a p q. wsame p q ==> wsame (a::p) (a::q)) /\
  (!a p. wsame (a::wflip a::p) p)
End

Theorem wsame_normalizes:
  !p q. wsame p q ==> wnorm p = wnorm q
Proof
  ho_match_mp_tac wsame_ind >> simp[wnorm_def,wpush_undo] >> metis_tac[]
QED

Theorem wpush_equivalent:
  !p. wsame (a::p) (wpush a p)
Proof
  Cases >> rw[wpush_def] >> metis_tac[wsame_rules]
QED

Theorem wnorm_equivalent:
  !p. wsame p (wnorm p)
Proof
  Induct >> simp[wnorm_def] >> metis_tac[wsame_rules,wpush_equivalent]
QED

Theorem wnorm_complete:
  wsame p q <=> wnorm p = wnorm q
Proof
  metis_tac[wsame_normalizes,wnorm_equivalent,wsame_rules]
QED

Theorem wreduced_fixed:
  !w. wreduced w ==> wnorm w = w
Proof
  Induct >> rw[wnorm_def,wreduced_def] >> Cases_on `w` >> gvs[wpush_def]
QED

Theorem wnorm_idempotent[simp]:
  wnorm (wnorm w) = wnorm w
Proof
  simp[wreduced_fixed]
QED

Definition hword_def:
  hword b (HId x) = [] /\
  hword b (HEdge e) = [(e,b)] /\
  hword b (HInv p) = hword (~b) p /\
  hword b (HSeq p q) =
    if b then hword T q ++ hword T p else hword F p ++ hword F q
End

Definition wsrc_def:
  wsrc dom cod (e,b) = if b then cod e else dom e
End

Definition wdst_def:
  wdst dom cod (e,b) = if b then dom e else cod e
End

Definition wstep_def:
  wstep up down (e,b) x = if b then down e x else up e x
End

Definition wwalk_def:
  wwalk up down [] x = x /\
  wwalk up down (a::p) x = wwalk up down p (wstep up down a x)
End

Definition wroute_def:
  wroute dom cod s [] t = (s = t) /\
  wroute dom cod s (a::p) t = (s = wsrc dom cod a /\ wroute dom cod (wdst dom cod a) p t)
End

Theorem wroute_append:
  !p s. wroute dom cod s (p ++ q) t <=>
     ?m. wroute dom cod s p m /\ wroute dom cod m q t
Proof
  Induct >> simp[wroute_def] >> metis_tac[]
QED

Theorem wwalk_append:
  !p x. wwalk up down (p ++ q) x = wwalk up down q (wwalk up down p x)
Proof
  Induct >> simp[wwalk_def]
QED

Theorem wwalk_serialization:
  !p b x. wwalk up down (hword b p) x = hact up down b p x
Proof
  Induct >> rw[hword_def,hact_def,wwalk_append,wwalk_def,wstep_def]
QED

Theorem wroute_serialization:
  !p. hpath_ok dom cod p ==> !b.
     wroute dom cod (hend dom cod b p) (hword b p) (hend dom cod (~b) p)
Proof
  Induct >> rw[hpath_ok_def,hdom_def,hcod_def] >> Cases_on `b` >>
  gvs[hdom_def,hcod_def,FORALL_BOOL,hend_def,hword_def,wsrc_def,wdst_def,wroute_def,wroute_append] >> TRY (metis_tac[])
QED

Theorem wflip_frame:
  hframe fam dom cod up down /\ fam (wsrc dom cod a) x ==>
  fam (wdst dom cod a) (wstep up down a x) /\
  wstep up down (wflip a) (wstep up down a x) = x
Proof
  Cases_on `a` >> Cases_on `r` >> simp[wsrc_def,wdst_def,wstep_def,wflip_def,hframe_def]
QED

Theorem wflip_ends[simp]:
  wsrc dom cod (wflip a) = wdst dom cod a /\
  wdst dom cod (wflip a) = wsrc dom cod a
Proof
  Cases_on `a` >> Cases_on `r` >> simp[wsrc_def,wdst_def,wflip_def]
QED

Theorem wpush_route:
  !p. wroute dom cod (wdst dom cod a) p t ==>
      wroute dom cod (wsrc dom cod a) (wpush a p) t
Proof
  Cases >> rw[wpush_def,wroute_def] >> gvs[wroute_def]
QED

Theorem wnorm_route:
  !p s t. wroute dom cod s p t ==> wroute dom cod s (wnorm p) t
Proof
  Induct >> simp[wnorm_def,wroute_def] >> metis_tac[wpush_route]
QED

Theorem wpush_walk:
  !p. hframe fam dom cod up down /\ fam (wsrc dom cod a) x ==>
     wwalk up down (wpush a p) x = wwalk up down p (wstep up down a x)
Proof
  Cases >> rw[wpush_def,wwalk_def] >> metis_tac[wflip_frame]
QED

Theorem wnorm_walk:
  !p s t x. hframe fam dom cod up down /\ wroute dom cod s p t /\ fam s x ==>
    wwalk up down (wnorm p) x = wwalk up down p x
Proof
  Induct >> rw[wnorm_def,wroute_def,wwalk_def] >> metis_tac[wflip_frame,wpush_walk]
QED

Theorem hpath_execution_by_normal_form:
  hframe fam dom cod up down /\ hpath_ok dom cod p /\ fam (hend dom cod b p) x ==>
  wwalk up down (wnorm (hword b p)) x = hact up down b p x
Proof
  metis_tac[wwalk_serialization,wroute_serialization,wnorm_walk]
QED

Theorem normal_form_preserves_pathover:
  hframe fam dom cod up down /\ hparallel dom cod p q /\
  wnorm (hword F p) = wnorm (hword F q) ==>
    (hpathover fam dom cod up down p x y <=> hpathover fam dom cod up down q x y)
Proof
  rw[hpathover_def,hparallel_def,hdom_def] >>
  metis_tac[hpath_execution_by_normal_form]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "freeGroupoidWords");
