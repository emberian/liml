Theory groupoidDescent
Ancestors
  fiberSections fiberTwoCells

(* Each base world x has its own groupoid C x. On an overlap of two
   charts y,z, trans y z supplies an actual arrow between the two local
   witnesses in that fiber. Agreement on triple overlaps is observable. *)
Definition gd_data_def:
  gd_data C Y p obj trans <=>
   (!y z. Y y /\ Y z /\ p y = p z ==> (C (p y)).gh (obj y) (obj z) (trans y z)) /\
   (!y. Y y ==> trans y y = (C (p y)).gi (obj y)) /\
   (!y z w. Y y /\ Y z /\ Y w /\ p y = p z /\ p z = p w ==>
     (C (p y)).gm (trans y z) (trans z w) = trans y w)
End

Definition gd_gluing_def:
  gd_gluing C Y p obj trans global chart <=>
   (!y. Y y ==> (C (p y)).gh (global (p y)) (obj y) (chart y)) /\
   (!y z. Y y /\ Y z /\ p y = p z ==>
     (C (p y)).gm (chart y) (trans y z) = chart z)
End

Theorem gd_split_gluing:
  section_cover X Y p /\ section_splitting X Y p pick /\ gd_data C Y p obj trans ==>
  gd_gluing C Y p obj trans (obj o pick) (λy. trans (pick (p y)) y)
Proof
  simp[section_cover_def,section_splitting_def,gd_data_def,gd_gluing_def] >> metis_tac[]
QED

Theorem gd_left_cancel:
  g_laws D /\ D.gh a b u /\ D.gh b c v /\ D.gh b c w /\ D.gm u v = D.gm u w ==>
  v = w
Proof
  metis_tac[g_assoc,g_opposite,g_endpoint_units]
QED

Theorem gd_loop_unit[local]:
  g_laws D /\ D.gh a b u /\ D.gh b b t /\ D.gm u t = u ==>
  t = D.gi b
Proof
  metis_tac[g_identity,g_endpoint_units,gd_left_cancel]
QED

Theorem gd_triangle[local]:
  g_laws D /\ D.gh a b u /\ D.gh b c t /\ D.gh c d s /\ D.gh b d r /\
  D.gm u t = v /\ D.gm v s = w /\ D.gm u r = w ==> D.gm t s = r
Proof
  rpt strip_tac >>
  `D.gh b d (D.gm t s)` by metis_tac[g_product] >>
  `D.gm u (D.gm t s) = D.gm u r` by metis_tac[g_assoc] >>
  metis_tac[gd_left_cancel]
QED

(* A compatible global boundary forces every local triangle to commute.
   This converse uses invertibility of the chart arrows. Merely testing
   the existence of separate arrows on pairwise overlaps cannot suffice. *)
Theorem gd_gluing_enforces_cocycle:
  (!x. g_laws (C x)) /\ gd_gluing C Y p obj trans global chart /\
  (!y z. Y y /\ Y z /\ p y = p z ==> (C (p y)).gh (obj y) (obj z) (trans y z)) ==>
  gd_data C Y p obj trans
Proof
  rw[gd_gluing_def,gd_data_def]
  >- metis_tac[gd_loop_unit] >>
  irule gd_triangle >> conj_tac >- simp[] >>
  qexistsl_tac [`global (p w)`,`obj y`,`obj z`,`obj w`,`chart y`,`chart z`,`chart w`] >>
  metis_tac[]
QED

(* Compare an arbitrary gluing with the canonical representative at a
   selected chart. Commuting with its local identifications determines
   the comparison uniquely. Changing the selected chart therefore
   preserves the glued object up to a specific, composable isomorphism. *)
Theorem gd_comparison_unique:
  section_cover X Y p /\ section_splitting X Y p pick /\
  (!x. g_laws (C x)) /\ gd_data C Y p obj trans /\
  gd_gluing C Y p obj trans global chart /\ X x ==>
   ?!a. (C x).gh (global x) (obj (pick x)) a /\
        !y. Y y /\ p y = x ==> (C x).gm a (trans (pick x) y) = chart y
Proof
  simp[section_cover_def,section_splitting_def,gd_gluing_def,gd_data_def,
       EXISTS_UNIQUE_THM] >> strip_tac >> conj_tac
  >- (qexists_tac `chart (pick x)` >> metis_tac[]) >>
  metis_tac[g_endpoint_units]
QED

Theorem gd_change_pick_coherence:
  section_splitting X Y p i /\ section_splitting X Y p j /\
  section_splitting X Y p k /\ gd_data C Y p obj trans /\ X x ==>
  (C x).gh (obj (i x)) (obj (j x)) (trans (i x) (j x)) /\
  (C x).gm (trans (i x) (j x)) (trans (j x) (k x)) = trans (i x) (k x)
Proof
  simp[section_splitting_def,gd_data_def] >> metis_tac[]
QED

(* A one-object fiber with two distinct arrows, F (unit) and T (flip).
   The three pairwise flips are invertible and compose to a nonidentity
   around the triangle. No choice of a global witness and charts glues
   those transitions. *)
Definition gd_bits_def:
  gd_bits = <| gh := λ(x:unit) (y:unit) (a:bool). T; gi := λx. F;
               gm := λa b. a <> b; gr := I |>
End

Theorem gd_bits_laws:
  g_laws gd_bits
Proof
  simp[gd_bits_def,g_laws_def,FORALL_BOOL]
QED

Theorem gd_incoherent_three_chart_obstruction:
  (!i j:num. gd_bits.gh () () (i <> j) /\
     gd_bits.gm (i <> j) (j <> i) = gd_bits.gi ()) /\
  ~(?global chart. gd_gluing (K gd_bits) (λi:num. i < 3) (K ()) (K ())
                     (λi j. i <> j) global chart)
Proof
  simp[gd_bits_def,gd_gluing_def] >> rpt strip_tac >> CCONTR_TAC >> fs[] >>
  first_x_assum (fn th => map_every (fn pair => mp_tac (Q.SPECL pair th))
     [[`0`,`1`],[`1`,`2`],[`0`,`2`]]) >> simp[] >> metis_tac[]
QED

Theorem gd_coherent_two_chart_change:
  gd_data (K gd_bits) (K T) (K ()) (K ()) (λ(i:bool) j. i <> j) /\
  gd_gluing (K gd_bits) (K T) (K ()) (K ()) (λ(i:bool) j. i <> j) (K ()) I /\
  gd_bits.gm F T <> gd_bits.gm F F
Proof
  simp[gd_data_def,gd_gluing_def,gd_bits_def,FORALL_BOOL]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "groupoidDescent");
