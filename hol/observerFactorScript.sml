Theory observerFactor
Ancestors observerRefoliation list pair pred_set

(* Tables are ordered (alternative,reading) pairs. Even equal candidate
   words have independent positions. Consent relates positions of two
   specific tables held at named cuts. *)
Definition ofc_direct_def:
  ofc_direct (a:(num#num)list) (c:(num#num)list) ac i =
    {k | i < LENGTH a /\ k < LENGTH c /\ SND (EL i a) = SND (EL k c) /\ ac i k}
End
Definition ofc_middle_def:
  ofc_middle a b ab i = ofc_direct a b ab i
End
Definition ofc_cover_def:
  ofc_cover a b c ab bc ac i j =
    if j IN ofc_middle a b ab i then ofc_direct a c ac i INTER ofc_direct b c bc j
    else {}
End
Definition ofc_late_def:
  ofc_late a b c ab bc ac i = {k | ?j. k IN ofc_cover a b c ab bc ac i j}
End
Definition ofc_early_def:
  ofc_early a b c ab bc ac i =
    {j | j IN ofc_middle a b ab i /\ ofc_cover a b c ab bc ac i j = ofc_direct a c ac i}
End
Definition ofc_observers_def:
  ofc_observers see a b c ab bc ac i =
    {j | j IN ofc_middle a b ab i /\
         IMAGE see (ofc_cover a b c ab bc ac i j) = IMAGE see (ofc_direct a c ac i)}
End

Theorem ofc_factor_witness:
  k IN ofc_cover a b c ab bc ac i j <=>
    k IN ofc_direct a c ac i /\ j IN ofc_middle a b ab i /\ k IN ofc_direct b c bc j
Proof simp[ofc_cover_def] >> rw[]
QED

Theorem ofc_sealed:
  ofc_cover a b c ab bc ac i j SUBSET ofc_late a b c ab bc ac i /\
  ofc_late a b c ab bc ac i SUBSET ofc_direct a c ac i
Proof simp[ofc_late_def,ofc_factor_witness,SUBSET_DEF] >> metis_tac[]
QED

(* An open caller may request any position in asks. When the intermediate
   position must be committed first, the exact weakest assumption on the
   caller is exclusion of the residual for that particular intermediate. *)
Theorem ofc_open_consumer:
  asks SUBSET ofc_direct a c ac i ==>
  ((?j. j IN ofc_middle a b ab i /\ asks SUBSET ofc_cover a b c ab bc ac i j) <=>
   (?j. j IN ofc_middle a b ab i /\
        DISJOINT asks (oro_new (ofc_cover a b c ab bc ac i j) (ofc_direct a c ac i))))
Proof simp[oro_new_def,DISJOINT_ALT,SUBSET_DEF] >> metis_tac[]
QED

Theorem ofc_timing:
  (ofc_late a b c ab bc ac i = ofc_direct a c ac i <=>
    !k. k IN ofc_direct a c ac i ==> ?j. j IN ofc_middle a b ab i /\ k IN ofc_direct b c bc j) /\
  (j IN ofc_early a b c ab bc ac i <=>
     j IN ofc_middle a b ab i /\ !k. k IN ofc_direct a c ac i ==> k IN ofc_direct b c bc j)
Proof simp[ofc_late_def,ofc_early_def,EXTENSION,ofc_factor_witness] >> metis_tac[]
QED

Theorem ofc_committed_implies_late:
  (?j. j IN ofc_early a b c ab bc ac i) ==> ofc_late a b c ab bc ac i = ofc_direct a c ac i
Proof metis_tac[ofc_timing]
QED

(* If the continuation consumes only a readout of the end position,
   an authorized substitute may serve. This checks all possible
   predicates a downstream client could place on that readout. *)
Theorem ofc_observer_exact:
  j IN ofc_observers see a b c ab bc ac i <=>
    j IN ofc_middle a b ab i /\
    !k. k IN ofc_direct a c ac i ==>
      ?l. l IN ofc_cover a b c ab bc ac i j /\ see l = see k
Proof
  simp[ofc_observers_def,EXTENSION,IN_IMAGE,ofc_factor_witness] >> metis_tac[]
QED

Theorem ofc_predicate_exact:
  j IN ofc_observers see a b c ab bc ac i <=>
    j IN ofc_middle a b ab i /\
    !P. (IMAGE see (ofc_cover a b c ab bc ac i j) SUBSET P <=>
         IMAGE see (ofc_direct a c ac i) SUBSET P)
Proof simp[oro_all_predicates,ofc_observers_def]
QED

Theorem ofc_open_identity:
  ofc_observers I a b c ab bc ac i = ofc_early a b c ab bc ac i
Proof simp[ofc_observers_def,ofc_early_def,IMAGE_I]
QED

Theorem ofc_refine_observation:
  (!x y. x IN ofc_direct a c ac i /\ y IN ofc_direct a c ac i /\
         fine x = fine y ==> coarse x = coarse y) ==>
  ofc_observers fine a b c ab bc ac i SUBSET ofc_observers coarse a b c ab bc ac i
Proof simp[SUBSET_DEF,ofc_observer_exact,ofc_factor_witness] >> metis_tac[]
QED
