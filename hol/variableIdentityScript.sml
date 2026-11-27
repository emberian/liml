Theory variableIdentity
Ancestors
  fiberTwoCells pair

(* The total identity context x:A, y:A, p:Id(x,y).  The endpoints
   remain part of every path value, even when arrow codes are reused. *)
Datatype:
  vi_path = <| vi_left : 'a; vi_right : 'a; vi_edge : 'b |>
End

Definition vi_typed_def:
  vi_typed C X <=> C.gh X.vi_left X.vi_right X.vi_edge
End

Definition vi_refl_def:
  vi_refl C x = <| vi_left := x; vi_right := x; vi_edge := C.gi x |>
End

Definition vi_square_def:
  vi_square C X Y s <=>
    vi_typed C X /\ vi_typed C Y /\
    C.gh X.vi_left Y.vi_left (FST s) /\ C.gh X.vi_right Y.vi_right (SND s) /\
    C.gm X.vi_edge (SND s) = C.gm (FST s) Y.vi_edge
End

Definition vi_id_def:
  vi_id C X = (C.gi X.vi_left, C.gi X.vi_right)
End

Definition vi_mult_def:
  vi_mult C s t = (C.gm (FST s) (FST t), C.gm (SND s) (SND t))
End

Definition vi_con_def:
  vi_con C X = (C.gi X.vi_left, X.vi_edge)
End

Theorem vi_diag_square:
  g_laws C /\ C.gh a b u ==> vi_square C (vi_refl C a) (vi_refl C b) (u,u)
Proof
  simp[vi_square_def,vi_refl_def,vi_typed_def] >> metis_tac[g_identity,g_endpoint_units]
QED

Theorem vi_con_square:
  g_laws C /\ vi_typed C X ==> vi_square C (vi_refl C X.vi_left) X (vi_con C X)
Proof
  simp[vi_con_def,vi_square_def,vi_refl_def,vi_typed_def] >>
  metis_tac[g_identity,g_endpoint_units]
QED

(* This is the factorisation square for the contraction of the arrow
   context onto its diagonal.  It uses the commuting-square condition. *)
Theorem vi_con_natural:
  g_laws C /\ vi_square C X Y s ==>
    vi_mult C (vi_con C X) s = vi_mult C (FST s,FST s) (vi_con C Y)
Proof
  simp[vi_square_def,vi_mult_def,vi_con_def] >> metis_tac[g_endpoint_units]
QED

Definition vi_transport_def:
  vi_transport C u p v = C.gm (C.gr u) (C.gm p v)
End

Theorem vi_transport_characterization:
  g_laws C /\ C.gh a x p /\ C.gh a b u /\ C.gh x y v /\ C.gh b y q ==>
     (C.gm p v = C.gm u q <=> vi_transport C u p v = q)
Proof
  strip_tac >>
  `C.gm (C.gr u) u = C.gi b /\ C.gm u (C.gr u) = C.gi a` by metis_tac[g_opposite] >>
  `C.gh a y (C.gm p v)` by metis_tac[g_product] >>
  `C.gm (C.gi a) (C.gm p v) = C.gm p v /\ C.gm (C.gi b) q = q`
     by metis_tac[g_endpoint_units] >>
  simp[vi_transport_def] >> eq_tac >> strip_tac
  >- metis_tac[g_assoc] >>
  `C.gm u (C.gm (C.gr u) (C.gm p v)) = C.gm p v` by metis_tac[g_assoc] >>
  metis_tac[]
QED

Theorem vi_transport_total:
  g_laws C /\ C.gh a x p /\ C.gh a b u /\ C.gh x y v ==>
   C.gh b y (vi_transport C u p v) /\ C.gm p v = C.gm u (vi_transport C u p v)
Proof
  strip_tac >>
  `C.gh b y (vi_transport C u p v)`
      by (simp[vi_transport_def] >> metis_tac[g_product,g_opposite]) >>
  metis_tac[vi_transport_characterization]
QED

(* P is a displayed collection of sets on the total identity context.
   move transports an inhabitant over one square and is functorial on
   well-typed inputs.  These are semantic rules of the groupoid model. *)
Definition vi_motive_def:
  vi_motive C P move <=>
    (!X Y s d. vi_square C X Y s /\ P X d ==> P Y (move X Y s d)) /\
    (!X d. vi_typed C X /\ P X d ==> move X X (vi_id C X) d = d) /\
    (!X Y Z s t d. vi_square C X Y s /\ vi_square C Y Z t /\ P X d ==>
       move X Z (vi_mult C s t) d = move Y Z t (move X Y s d))
End

Definition vi_datum_def:
  vi_datum C P move d <=>
    (!a. P (vi_refl C a) (d a)) /\
    (!a b u. C.gh a b u ==> move (vi_refl C a) (vi_refl C b) (u,u) (d a) = d b)
End

Definition vi_section_def:
  vi_section C P move h <=>
    (!X. vi_typed C X ==> P X (h X)) /\
    (!X Y s. vi_square C X Y s ==> move X Y s (h X) = h Y)
End

Definition vi_J_def:
  vi_J C move d X = move (vi_refl C X.vi_left) X (vi_con C X) (d X.vi_left)
End

Theorem vi_J_formation:
  g_laws C /\ vi_motive C P move /\ vi_datum C P move d /\ vi_typed C X ==>
    P X (vi_J C move d X)
Proof
  strip_tac >> simp[vi_J_def] >> metis_tac[vi_motive_def,vi_datum_def,vi_con_square]
QED

Theorem vi_J_beta:
  g_laws C /\ vi_motive C P move /\ vi_datum C P move d ==>
    vi_J C move d (vi_refl C a) = d a
Proof
  strip_tac >>
  `vi_typed C (vi_refl C a)` by simp[vi_typed_def,vi_refl_def,g_identity] >>
  `move (vi_refl C a) (vi_refl C a) (vi_id C (vi_refl C a)) (d a) = d a`
     by metis_tac[vi_motive_def,vi_datum_def] >>
  fs[vi_J_def,vi_id_def,vi_con_def,vi_refl_def]
QED

Theorem vi_comp_rule:
  vi_motive C P move /\ vi_square C X Y s /\ vi_square C Y Z t /\ P X d ==>
    move Y Z t (move X Y s d) = move X Z (vi_mult C s t) d
Proof
  metis_tac[vi_motive_def]
QED

Theorem vi_J_natural:
  g_laws C /\ vi_motive C P move /\ vi_datum C P move d /\ vi_square C X Y s ==>
     move X Y s (vi_J C move d X) = vi_J C move d Y
Proof
  strip_tac >>
  `vi_typed C X /\ vi_typed C Y /\ C.gh X.vi_left Y.vi_left (FST s)` by fs[vi_square_def] >>
  `vi_square C (vi_refl C X.vi_left) X (vi_con C X) /\
    vi_square C (vi_refl C Y.vi_left) Y (vi_con C Y)` by metis_tac[vi_con_square] >>
  `vi_square C (vi_refl C X.vi_left) (vi_refl C Y.vi_left) (FST s,FST s)` by metis_tac[vi_diag_square] >>
  `P (vi_refl C X.vi_left) (d X.vi_left) /\
    move (vi_refl C X.vi_left) (vi_refl C Y.vi_left) (FST s,FST s) (d X.vi_left) = d Y.vi_left`
    by metis_tac[vi_datum_def] >>
  `move X Y s (vi_J C move d X) =
    move (vi_refl C X.vi_left) Y (vi_mult C (vi_con C X) s) (d X.vi_left)`
    by (simp[vi_J_def] >> metis_tac[vi_comp_rule]) >>
  `move (vi_refl C X.vi_left) Y (vi_mult C (FST s,FST s) (vi_con C Y)) (d X.vi_left) =
    move (vi_refl C Y.vi_left) Y (vi_con C Y)
      (move (vi_refl C X.vi_left) (vi_refl C Y.vi_left) (FST s,FST s) (d X.vi_left))`
    by metis_tac[vi_comp_rule] >>
  metis_tac[vi_con_natural,vi_J_def]
QED

Theorem vi_J_section:
  g_laws C /\ vi_motive C P move /\ vi_datum C P move d ==>
    vi_section C P move (vi_J C move d)
Proof
  simp[vi_section_def] >> metis_tac[vi_J_formation,vi_J_natural]
QED

Theorem vi_J_unique:
  g_laws C /\ vi_section C P move h /\ (!a. h (vi_refl C a) = d a) /\ vi_typed C X ==>
    h X = vi_J C move d X
Proof
  strip_tac >>
  `vi_square C (vi_refl C X.vi_left) X (vi_con C X)` by metis_tac[vi_con_square] >>
  metis_tac[vi_J_def,vi_section_def]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "variableIdentity");
