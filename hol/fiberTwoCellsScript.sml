Theory fiberTwoCells
Ancestors
  combin

(* Arrows are elements of an ambient associative multiplication. A boundary
   gh x y says which products have a geometric meaning. A disjointly tagged
   arrow representation can use an absorbing value for noncomposable pairs.
   No statement below admits an arrow without its boundary. *)
Datatype:
  fiber_groupoid = <| gh : 'a -> 'a -> 'b -> bool ; gi : 'a -> 'b ;
                      gm : 'b -> 'b -> 'b ; gr : 'b -> 'b |>
End

Definition g_laws_def:
  g_laws C <=>
    (!x. C.gh x x (C.gi x)) /\
    (!x y z p q. C.gh x y p /\ C.gh y z q ==> C.gh x z (C.gm p q)) /\
    (!p q r. C.gm (C.gm p q) r = C.gm p (C.gm q r)) /\
    (!x y p. C.gh x y p ==>
       C.gm (C.gi x) p = p /\ C.gm p (C.gi y) = p /\
       C.gh y x (C.gr p) /\ C.gm p (C.gr p) = C.gi x /\ C.gm (C.gr p) p = C.gi y)
End

Theorem g_product:
  g_laws C /\ C.gh x y p /\ C.gh y z q ==> C.gh x z (C.gm p q)
Proof
  rw[g_laws_def] >> metis_tac[]
QED

Theorem g_assoc:
  g_laws C ==> C.gm (C.gm p q) r = C.gm p (C.gm q r)
Proof
  rw[g_laws_def] >> metis_tac[]
QED

Theorem g_identity:
  g_laws C ==> C.gh x x (C.gi x)
Proof
  rw[g_laws_def] >> metis_tac[]
QED

Theorem g_endpoint_units:
  g_laws C /\ C.gh x y p ==>
   C.gm (C.gi x) p = p /\ C.gm p (C.gi y) = p
Proof
  rw[g_laws_def] >> metis_tac[]
QED

Theorem g_opposite:
  g_laws C /\ C.gh x y p ==> C.gh y x (C.gr p) /\
       C.gm p (C.gr p) = C.gi x /\ C.gm (C.gr p) p = C.gi y
Proof
  rw[g_laws_def] >> metis_tac[]
QED

Datatype:
  fiber_functor = <| fv : 'a -> 'c ; fa : 'a -> 'a -> 'b -> 'd |>
End

Definition ff_maps_def:
  ff_maps C D f <=>
   (!x y p. C.gh x y p ==> D.gh (f.fv x) (f.fv y) (f.fa x y p)) /\
   (!x. f.fa x x (C.gi x) = D.gi (f.fv x)) /\
   (!x y z p q. C.gh x y p /\ C.gh y z q ==>
      f.fa x z (C.gm p q) = D.gm (f.fa x y p) (f.fa y z q))
End

Definition ff_identity_def:
  ff_identity = <| fv := I ; fa := (\x y. I) |>
End

Definition ff_after_def:
  ff_after f g = <| fv := (\x. g.fv (f.fv x)) ;
      fa := (\x y p. g.fa (f.fv x) (f.fv y) (f.fa x y p)) |>
End

Theorem identity_functor:
  ff_maps C C ff_identity
Proof
  simp[ff_identity_def,ff_maps_def]
QED

Theorem compose_functors:
  ff_maps C D f /\ ff_maps D E g ==> ff_maps C E (ff_after f g)
Proof
  rw[ff_maps_def,ff_after_def] >> metis_tac[]
QED

Theorem functor_associator:
  ff_after f (ff_after g h) = ff_after (ff_after f g) h
Proof
  simp[ff_after_def]
QED

Theorem functor_unitors:
  ff_after f ff_identity = f /\ ff_after ff_identity f = f
Proof
  simp[DB.fetch "fiberTwoCells" "fiber_functor_component_equality",ff_identity_def,ff_after_def,FUN_EQ_THM]
QED

Definition cell_between_def:
  cell_between C D f g eta <=>
    ff_maps C D f /\ ff_maps C D g /\
    (!x. D.gh (f.fv x) (g.fv x) (eta x)) /\
    (!x y p. C.gh x y p ==>
       D.gm (f.fa x y p) (eta y) = D.gm (eta x) (g.fa x y p))
End

Definition cf_unit_def:
  cf_unit D f x = D.gi (f.fv x)
End

Definition cf_vert_def:
  cf_vert D alpha beta x = D.gm (alpha x) (beta x)
End

Definition cf_inv_def:
  cf_inv D alpha x = D.gr (alpha x)
End

Definition cf_horiz_def:
  cf_horiz E f g h alpha beta x =
    E.gm (h.fa (f.fv x) (g.fv x) (alpha x)) (beta (g.fv x))
End

Theorem cell_functors:
  cell_between C D f g alpha ==> ff_maps C D f /\ ff_maps C D g
Proof
  rw[cell_between_def] >> metis_tac[]
QED

Theorem component_typed:
  cell_between C D f g alpha ==> D.gh (f.fv x) (g.fv x) (alpha x)
Proof
  rw[cell_between_def] >> metis_tac[]
QED

Theorem component_natural:
  cell_between C D f g alpha /\ C.gh x y p ==>
       D.gm (f.fa x y p) (alpha y) = D.gm (alpha x) (g.fa x y p)
Proof
  rw[cell_between_def] >> metis_tac[]
QED

Theorem mapped_arrow:
  ff_maps C D f /\ C.gh x y p ==> D.gh (f.fv x) (f.fv y) (f.fa x y p)
Proof
  rw[ff_maps_def] >> metis_tac[]
QED

Theorem mapped_product:
  ff_maps C D f /\ C.gh x y p /\ C.gh y z q ==>
   f.fa x z (C.gm p q) = D.gm (f.fa x y p) (f.fa y z q)
Proof
  rw[ff_maps_def] >> metis_tac[]
QED

Theorem unit_cell:
  g_laws D /\ ff_maps C D f ==> cell_between C D f f (cf_unit D f)
Proof
  rw[cell_between_def,cf_unit_def] >- metis_tac[g_identity] >>
  metis_tac[mapped_arrow,g_endpoint_units]
QED

Theorem vertical_cells:
  g_laws D /\ cell_between C D f g alpha /\ cell_between C D g h beta ==>
    cell_between C D f h (cf_vert D alpha beta)
Proof
  strip_tac >> simp[cell_between_def,cf_vert_def] >>
  conj_tac >- metis_tac[cell_functors] >>
  conj_tac >- metis_tac[cell_functors] >>
  conj_tac >- metis_tac[g_product,component_typed] >>
  rpt strip_tac >>
  `D.gm (f.fa x y p) (alpha y) = D.gm (alpha x) (g.fa x y p)`
      by metis_tac[component_natural] >>
  `D.gm (g.fa x y p) (beta y) = D.gm (beta x) (h.fa x y p)`
      by metis_tac[component_natural] >> metis_tac[g_assoc]
QED

Theorem cell_vertical_associator:
  g_laws D ==> cf_vert D (cf_vert D a b) c = cf_vert D a (cf_vert D b c)
Proof
  simp[FUN_EQ_THM,cf_vert_def,g_assoc]
QED

Theorem cell_unitors:
  g_laws D /\ cell_between C D f g a ==>
   cf_vert D (cf_unit D f) a = a /\ cf_vert D a (cf_unit D g) = a
Proof
  rw[FUN_EQ_THM,cf_vert_def,cf_unit_def] >>
  metis_tac[component_typed,g_endpoint_units]
QED

Theorem cell_inverse_products:
  g_laws D /\ cell_between C D f g a ==>
    cf_vert D a (cf_inv D a) = cf_unit D f /\
    cf_vert D (cf_inv D a) a = cf_unit D g
Proof
  rw[FUN_EQ_THM,cf_vert_def,cf_unit_def,cf_inv_def] >>
  metis_tac[component_typed,g_opposite]
QED


Theorem inverse_square:
  g_laws D /\ D.gh ax ay u /\ D.gh bx by' v /\
  D.gh ax bx a /\ D.gh ay by' b /\ D.gm u b = D.gm a v ==>
    D.gm v (D.gr b) = D.gm (D.gr a) u
Proof
  strip_tac >>
  `D.gm (D.gr a) a = D.gi bx /\ D.gm b (D.gr b) = D.gi ay` by metis_tac[g_opposite] >>
  `D.gm (D.gi bx) v = v /\ D.gm u (D.gi ay) = u` by metis_tac[g_endpoint_units] >>
  `D.gm (D.gm (D.gr a) a) v = v` by simp[] >>
  `D.gm (D.gr a) (D.gm a v) = v` by metis_tac[g_assoc] >>
  `D.gm (D.gm u b) (D.gr b) = u` by metis_tac[g_assoc] >>
  `D.gm (D.gr a) (D.gm (D.gm a v) (D.gr b)) = D.gm (D.gr a) u` by metis_tac[] >>
  metis_tac[g_assoc]
QED

Theorem inverse_cell:
  g_laws D /\ cell_between C D f g a ==>
  cell_between C D g f (cf_inv D a)
Proof
  strip_tac >> simp[cell_between_def,cf_inv_def] >>
  conj_tac >- metis_tac[cell_functors] >>
  conj_tac >- metis_tac[cell_functors] >>
  conj_tac >- metis_tac[component_typed,g_opposite] >>
  rpt strip_tac >>
  irule inverse_square >>
  metis_tac[component_typed,cell_functors,mapped_arrow,component_natural]
QED

Definition cf_map_def:
  cf_map f g h a x = h.fa (f.fv x) (g.fv x) (a x)
End

Definition cf_pre_def:
  cf_pre f b x = b (f.fv x)
End

Theorem pre_whisker:
  ff_maps C D f /\ cell_between D E g h b ==>
  cell_between C E (ff_after f g) (ff_after f h) (cf_pre f b)
Proof
  strip_tac >>
  `ff_maps C E (ff_after f g) /\ ff_maps C E (ff_after f h)`
    by metis_tac[cell_functors,compose_functors] >>
  simp[cell_between_def,ff_after_def,cf_pre_def] >>
  metis_tac[component_typed,component_natural,mapped_arrow]
QED

Theorem post_whisker:
  cell_between C D f g a /\ ff_maps D E h ==>
  cell_between C E (ff_after f h) (ff_after g h) (cf_map f g h a)
Proof
  strip_tac >>
  `ff_maps C E (ff_after f h) /\ ff_maps C E (ff_after g h)`
    by metis_tac[cell_functors,compose_functors] >>
  simp[cell_between_def,ff_after_def,cf_map_def] >>
  conj_tac >- metis_tac[component_typed,mapped_arrow] >>
  rpt strip_tac >>
  `D.gh (f.fv x) (f.fv y) (f.fa x y p) /\ D.gh (g.fv x) (g.fv y) (g.fa x y p)`
   by metis_tac[cell_functors,mapped_arrow] >>
  `E.gm (h.fa (f.fv x) (f.fv y) (f.fa x y p)) (h.fa (f.fv y) (g.fv y) (a y)) =
     h.fa (f.fv x) (g.fv y) (D.gm (f.fa x y p) (a y))` by metis_tac[mapped_product,component_typed] >>
  `E.gm (h.fa (f.fv x) (g.fv x) (a x)) (h.fa (g.fv x) (g.fv y) (g.fa x y p)) =
     h.fa (f.fv x) (g.fv y) (D.gm (a x) (g.fa x y p))` by metis_tac[mapped_product,component_typed] >>
  metis_tac[component_natural]
QED

Theorem horizontal_cells:
  g_laws E /\ cell_between C D f g a /\ cell_between D E h k b ==>
  cell_between C E (ff_after f h) (ff_after g k) (cf_horiz E f g h a b)
Proof
  strip_tac >>
  `cf_horiz E f g h a b = cf_vert E (cf_map f g h a) (cf_pre g b)` by simp[FUN_EQ_THM,cf_horiz_def,cf_vert_def,cf_map_def,cf_pre_def] >>
  metis_tac[vertical_cells,post_whisker,pre_whisker,cell_functors]
QED

Theorem horizontal_either_whiskering:
  cell_between C D f g a /\ cell_between D E h k b ==>
  cf_horiz E f g h a b = cf_vert E (cf_pre f b) (cf_map f g k a)
Proof
  rw[FUN_EQ_THM,cf_horiz_def,cf_vert_def,cf_map_def,cf_pre_def] >>
  metis_tac[component_natural,component_typed]
QED

(* Interchange compares actual functions returning arrows, rather than
   just whether there exists a natural transformation of those boundaries. *)
Theorem cell_interchange:
  g_laws E /\ cell_between C D f g a /\ cell_between C D g j a' /\
  cell_between D E h k b /\ cell_between D E k l b' ==>
  cf_horiz E f j h (cf_vert D a a') (cf_vert E b b') =
  cf_vert E (cf_horiz E f g h a b) (cf_horiz E g j k a' b')
Proof
  rw[FUN_EQ_THM,cf_horiz_def,cf_vert_def] >>
  `h.fa (f.fv x) (j.fv x) (D.gm (a x) (a' x)) =
   E.gm (h.fa (f.fv x) (g.fv x) (a x)) (h.fa (g.fv x) (j.fv x) (a' x))`
     by metis_tac[mapped_product,cell_functors,component_typed] >>
  `E.gm (h.fa (g.fv x) (j.fv x) (a' x)) (b (j.fv x)) =
   E.gm (b (g.fv x)) (k.fa (g.fv x) (j.fv x) (a' x))`
     by metis_tac[component_natural,component_typed] >>
  metis_tac[g_assoc]
QED

Definition receipt_shift_def:
  receipt_shift D a x r = D.gm r (a x)
End

Theorem receipt_changes_boundary:
  g_laws D /\ cell_between C D f g a /\ D.gh origin (f.fv x) r ==>
  D.gh origin (g.fv x) (receipt_shift D a x r)
Proof
  rw[receipt_shift_def] >> metis_tac[component_typed,g_product]
QED

Theorem receipt_shift_composes:
  g_laws D ==>
   receipt_shift D (cf_vert D a b) x r =
   receipt_shift D b x (receipt_shift D a x r)
Proof
  simp[receipt_shift_def,cf_vert_def] >> metis_tac[g_assoc]
QED

Theorem receipt_shift_roundtrip:
  g_laws D /\ cell_between C D f g a /\ D.gh origin (f.fv x) r ==>
   receipt_shift D (cf_inv D a) x (receipt_shift D a x r) = r
Proof
  rw[receipt_shift_def,cf_inv_def] >>
  `D.gm (a x) (D.gr (a x)) = D.gi (f.fv x)` by metis_tac[component_typed,g_opposite] >>
  metis_tac[g_assoc,g_endpoint_units]
QED


Theorem horizontal_associator:
  g_laws J /\ cell_between C D f g a /\ cell_between D E h k b /\
  cell_between E J m n c ==>
  cf_horiz J (ff_after f h) (ff_after g k) m (cf_horiz E f g h a b) c =
  cf_horiz J f g (ff_after h m) a (cf_horiz J h k m b c)
Proof
  rw[FUN_EQ_THM,cf_horiz_def,ff_after_def] >>
  `E.gh (h.fv (f.fv x)) (h.fv (g.fv x)) (h.fa (f.fv x) (g.fv x) (a x))`
     by metis_tac[cell_functors,component_typed,mapped_arrow] >>
  `E.gh (h.fv (g.fv x)) (k.fv (g.fv x)) (b (g.fv x))`
     by metis_tac[component_typed] >>
  `m.fa (h.fv (f.fv x)) (k.fv (g.fv x)) (E.gm (h.fa (f.fv x) (g.fv x) (a x)) (b (g.fv x))) =
     J.gm (m.fa (h.fv (f.fv x)) (h.fv (g.fv x)) (h.fa (f.fv x) (g.fv x) (a x)))
          (m.fa (h.fv (g.fv x)) (k.fv (g.fv x)) (b (g.fv x)))`
     by metis_tac[cell_functors,mapped_product] >>
  metis_tac[g_assoc]
QED

Theorem horizontal_unitors:
  g_laws D /\ cell_between C D f g a ==>
  cf_horiz D f g ff_identity a (cf_unit D ff_identity) = a /\
  cf_horiz D ff_identity ff_identity f (cf_unit C ff_identity) a = a
Proof
  rw[FUN_EQ_THM,cf_horiz_def,cf_unit_def,ff_identity_def]
  >- metis_tac[component_typed,g_endpoint_units] >>
  `f.fa x x (C.gi x) = D.gi (f.fv x)` by metis_tac[ff_maps_def,cell_functors] >>
  metis_tac[component_typed,g_endpoint_units]
QED

Theorem receipt_naturality:
  g_laws D /\ cell_between C D f g a /\ C.gh x y p ==>
   receipt_shift D a y (D.gm r (f.fa x y p)) =
   D.gm (receipt_shift D a x r) (g.fa x y p)
Proof
  rw[receipt_shift_def] >>
  `D.gm (f.fa x y p) (a y) = D.gm (a x) (g.fa x y p)`
     by metis_tac[component_natural] >>
  metis_tac[g_assoc]
QED


(* Completeness of this observation interface: to distinguish two components
   instantiate the source receipt with the identity at the chosen object. *)
Theorem receipt_shift_faithful:
  g_laws D /\ cell_between C D f g a /\ cell_between C D f g b ==>
  ((!x z r. D.gh z (f.fv x) r ==>
       receipt_shift D a x r = receipt_shift D b x r) <=> a = b)
Proof
  strip_tac >> eq_tac >> strip_tac >> simp[] >>
  simp[FUN_EQ_THM] >> gen_tac >>
  `D.gh (f.fv x) (f.fv x) (D.gi (f.fv x))` by metis_tac[g_identity] >>
  `D.gm (D.gi (f.fv x)) (a x) = D.gm (D.gi (f.fv x)) (b x)`
     by metis_tac[receipt_shift_def] >>
  metis_tac[component_typed,g_endpoint_units]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "fiberTwoCells");
