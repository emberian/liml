Theory groupoidIdentity
Ancestors
  fiberTwoCells

(* The context x:A, p:Id_A(a,x) over a fixed a.  A displayed arrow from
   (x,p) to (y,q) must carry this particular p to this particular q. *)
Definition based_hom_def:
  based_hom C a x p y q k <=>
    C.gh a x p /\ C.gh a y q /\ C.gh x y k /\ C.gm p k = q
End

Theorem based_comparison:
  g_laws C /\ C.gh a x p /\ C.gh a y q ==>
    based_hom C a x p y q (C.gm (C.gr p) q)
Proof
  strip_tac >>
  `C.gh x a (C.gr p) /\ C.gm p (C.gr p) = C.gi a` by metis_tac[g_opposite] >>
  simp[based_hom_def] >> metis_tac[g_product,g_assoc,g_endpoint_units]
QED

Theorem based_comparison_unique:
  g_laws C /\ based_hom C a x p y q k ==> k = C.gm (C.gr p) q
Proof
  simp[based_hom_def] >> strip_tac >>
  `C.gm (C.gr p) p = C.gi x` by metis_tac[g_opposite] >>
  metis_tac[g_assoc,g_endpoint_units]
QED

Theorem based_context_contractible:
  g_laws C /\ C.gh a x p /\ C.gh a y q ==>
    ?!k. based_hom C a x p y q k
Proof
  rw[EXISTS_UNIQUE_THM] >> metis_tac[based_comparison,based_comparison_unique]
QED

Theorem based_centre_arrow:
  g_laws C /\ C.gh a x p ==> based_hom C a a (C.gi a) x p p
Proof
  simp[based_hom_def] >> metis_tac[g_identity,g_endpoint_units]
QED

Theorem based_identity:
  g_laws C /\ C.gh a x p ==> based_hom C a x p x p (C.gi x)
Proof
  simp[based_hom_def] >> metis_tac[g_identity,g_endpoint_units]
QED

Theorem based_compose:
  g_laws C /\ based_hom C a x p y q k /\ based_hom C a y q z r h ==>
   based_hom C a x p z r (C.gm k h)
Proof
  simp[based_hom_def] >> metis_tac[g_product,g_assoc]
QED

Theorem based_inverse:
  g_laws C /\ based_hom C a x p y q k ==>
    based_hom C a y q x p (C.gr k)
Proof
  simp[based_hom_def] >> strip_tac >>
  `C.gm k (C.gr k) = C.gi x /\ C.gh y x (C.gr k)` by metis_tac[g_opposite] >>
  metis_tac[g_assoc,g_endpoint_units]
QED

(* A split set-valued dependent family on that context.  Laws for action
   are required only at well-typed paths, arrows and motive inhabitants.
   In particular P and move are allowed to inspect p, not merely x. *)
Definition based_motive_def:
  based_motive C a P move <=>
    (!x p y q k v. based_hom C a x p y q k /\ P x p v ==>
       P y q (move x p y q k v)) /\
    (!x p v. C.gh a x p /\ P x p v ==>
       move x p x p (C.gi x) v = v) /\
    (!x p y q k z r h v.
       based_hom C a x p y q k /\ based_hom C a y q z r h /\ P x p v ==>
       move x p z r (C.gm k h) v = move y q z r h (move x p y q k v))
End

Definition based_section_def:
  based_section C a P move s <=>
    (!x p. C.gh a x p ==> P x p (s x p)) /\
    (!x p y q k. based_hom C a x p y q k ==> move x p y q k (s x p) = s y q)
End

Definition groupoid_J_def:
  groupoid_J C a move d x p = move a (C.gi a) x p p d
End

Theorem groupoid_J_type:
  g_laws C /\ based_motive C a P move /\ P a (C.gi a) d /\ C.gh a x p ==>
    P x p (groupoid_J C a move d x p)
Proof
  rw[groupoid_J_def,based_motive_def] >> metis_tac[based_centre_arrow]
QED

Theorem groupoid_J_beta:
  g_laws C /\ based_motive C a P move /\ P a (C.gi a) d ==>
    groupoid_J C a move d a (C.gi a) = d
Proof
  rw[groupoid_J_def,based_motive_def] >> metis_tac[g_identity]
QED

Theorem groupoid_J_natural:
  g_laws C /\ based_motive C a P move /\ P a (C.gi a) d /\
  based_hom C a x p y q k ==>
    move x p y q k (groupoid_J C a move d x p) = groupoid_J C a move d y q
Proof
  strip_tac >>
  `C.gh a x p /\ C.gm p k = q` by metis_tac[based_hom_def] >>
  `based_hom C a a (C.gi a) x p p` by metis_tac[based_centre_arrow] >>
  fs[based_motive_def] >>
  qpat_x_assum `!x p y q k z r h v. _`
    (qspecl_then [`a`,`C.gi a`,`x`,`p`,`p`,`y`,`q`,`k`,`d`] mp_tac) >>
  simp[groupoid_J_def]
QED

Theorem groupoid_J_section:
  g_laws C /\ based_motive C a P move /\ P a (C.gi a) d ==>
    based_section C a P move (groupoid_J C a move d)
Proof
  simp[based_section_def] >> metis_tac[groupoid_J_type,groupoid_J_natural]
QED

Theorem groupoid_J_unique_on_typed_paths:
  g_laws C /\ based_section C a P move s /\ s a (C.gi a) = d /\ C.gh a x p ==>
    s x p = groupoid_J C a move d x p
Proof
  rw[groupoid_J_def,based_section_def] >> metis_tac[based_centre_arrow]
QED

(* Change of base along a functor, including functors that identify
   several paths.  Pull back the full path-indexed motive and its action. *)
Definition based_reindex_def:
  based_reindex f a P x p v = P (f.fv x) (f.fa a x p) v
End

Definition based_reindex_action_def:
  based_reindex_action f a move x p y q k v =
    move (f.fv x) (f.fa a x p) (f.fv y) (f.fa a y q) (f.fa x y k) v
End

Theorem based_map:
  ff_maps C D f /\ based_hom C a x p y q k ==>
    based_hom D (f.fv a) (f.fv x) (f.fa a x p)
      (f.fv y) (f.fa a y q) (f.fa x y k)
Proof
  simp[based_hom_def] >> metis_tac[mapped_arrow,mapped_product]
QED

Theorem based_motive_substitution:
  ff_maps C D f /\ based_motive D (f.fv a) P move ==>
    based_motive C a (based_reindex f a P) (based_reindex_action f a move)
Proof
  strip_tac >> rw[based_motive_def,based_reindex_def,based_reindex_action_def]
  >- (drule_all based_map >> fs[based_motive_def] >> metis_tac[])
  >- (`f.fa x x (C.gi x) = D.gi (f.fv x)` by fs[ff_maps_def] >>
      `D.gh (f.fv a) (f.fv x) (f.fa a x p)` by metis_tac[mapped_arrow] >>
      fs[based_motive_def])
  >> `C.gh x y k /\ C.gh y z h` by fs[based_hom_def] >>
     `f.fa x z (C.gm k h) = D.gm (f.fa x y k) (f.fa y z h)` by metis_tac[mapped_product] >>
     `based_hom D (f.fv a) (f.fv x) (f.fa a x p) (f.fv y) (f.fa a y q) (f.fa x y k)` by metis_tac[based_map] >>
     `based_hom D (f.fv a) (f.fv y) (f.fa a y q) (f.fv z) (f.fa a z r) (f.fa y z h)` by metis_tac[based_map] >>
     fs[based_motive_def]
QED

Theorem groupoid_J_substitution:
  ff_maps C D f ==>
    groupoid_J C a (based_reindex_action f a move) d x p =
    groupoid_J D (f.fv a) move d (f.fv x) (f.fa a x p)
Proof
  simp[groupoid_J_def,based_reindex_action_def,ff_maps_def]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "groupoidIdentity");
