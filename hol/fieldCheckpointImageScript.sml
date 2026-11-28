Theory fieldCheckpointImage
Ancestors bool

(* R relates a rooted source execution to an observable checkpoint. It may
   admit several views of one execution and many executions of one view. *)
Definition fci_image_def:
  fci_image R v <=> ?x. R x v
End

Definition fci_may_def:
  fci_may R P v <=> ?x. R x v /\ P x
End

Definition fci_must_def:
  fci_must R P v <=> !x. R x v ==> P x
End

Definition fci_positive_def:
  fci_positive R P v <=> fci_image R v /\ fci_must R P v
End

Definition fci_uniform_def:
  fci_uniform R P <=> !x y v. R x v /\ R y v ==> (P x <=> P y)
End

Definition fci_descends_def:
  fci_descends R P Q <=> !x v. R x v ==> (P x <=> Q v)
End

Theorem fci_positive_has_witness:
  fci_positive R P v ==> fci_may R P v
Proof simp[fci_positive_def,fci_image_def,fci_must_def,fci_may_def] >> metis_tac[]
QED

Theorem fci_uniform_iff:
  fci_uniform R P <=> !v. fci_image R v ==> (fci_may R P v <=> fci_must R P v)
Proof simp[fci_uniform_def,fci_image_def,fci_may_def,fci_must_def] >> metis_tac[]
QED

(* Relative to an inhabited checkpoint, the third possible observation is
   a split. A pair of actual histories witnesses it in both directions. *)
Theorem fci_mixed_witness:
  fci_may R P v /\ ~fci_must R P v <=> ?x y. R x v /\ R y v /\ P x /\ ~P y
Proof simp[fci_may_def,fci_must_def] >> metis_tac[]
QED

Theorem fci_no_descent_witness:
  ~fci_uniform R P <=> ?v x y. R x v /\ R y v /\ P x /\ ~P y
Proof simp[fci_uniform_def] >> metis_tac[]
QED

Theorem fci_descends_may:
  fci_descends R P (fci_may R P) <=> fci_uniform R P
Proof simp[fci_descends_def,fci_uniform_def,fci_may_def] >> metis_tac[]
QED

Theorem fci_descends_positive:
  fci_descends R P (fci_positive R P) <=> fci_uniform R P
Proof simp[fci_positive_def,fci_descends_def,fci_uniform_def,fci_image_def,fci_must_def] >> metis_tac[]
QED

Theorem fci_factor_unique:
  fci_descends R P Q /\ fci_descends R P Q' ==>
  !v. fci_image R v ==> (Q v <=> Q' v)
Proof simp[fci_descends_def,fci_image_def] >> metis_tac[]
QED

Theorem fci_factorization:
  fci_uniform R P <=>
  ?Q. fci_descends R P Q /\ !Q'. fci_descends R P Q' ==> !v. fci_image R v ==> (Q' v <=> Q v)
Proof
  eq_tac >- (strip_tac >> qexists_tac `fci_may R P` >> metis_tac[fci_descends_may,fci_factor_unique]) >>
  simp[fci_descends_def,fci_uniform_def] >> metis_tac[]
QED

(* These implications express the existential and universal projection laws
   for a relation, keeping the chosen source and checkpoint coupled. *)
Theorem fci_projection_laws:
  ((!v. fci_may R P v ==> Q v) <=> !x v. R x v /\ P x ==> Q v) /\
  ((!v. Q v ==> fci_must R P v) <=> !x v. R x v /\ Q v ==> P x)
Proof simp[fci_may_def,fci_must_def] >> metis_tac[]
QED

Definition fci_comp_def:
  fci_comp R next x w <=> ?v. R x v /\ next v w
End

(* A second-stage observation only has a source when its middle point does. *)
Definition fci_live_def:
  fci_live R next v w <=> fci_image R v /\ next v w
End

(* A first-stage checkpoint with no successor has no bearing on final descent. *)
Definition fci_active_def:
  fci_active R next x v <=> R x v /\ ?w. next v w
End

Theorem fci_compose:
  (fci_may (fci_comp R next) P w <=> fci_may next (fci_may R P) w) /\
  (fci_must (fci_comp R next) P w <=> fci_must next (fci_must R P) w) /\
  (fci_image (fci_comp R next) w <=> fci_image (fci_live R next) w)
Proof simp[fci_comp_def,fci_live_def,fci_may_def,fci_must_def,fci_image_def] >> metis_tac[]
QED

Theorem fci_positive_compose:
  fci_positive (fci_comp R next) P w <=> fci_positive (fci_live R next) (fci_positive R P) w
Proof simp[fci_positive_def,fci_comp_def,fci_live_def,fci_image_def,fci_must_def] >> metis_tac[]
QED

(* The same witness a must work for every source and every reachable middle
   point. Projecting each middle point's existential first would forget a. *)
Theorem fci_common_witness_compose:
  (?a. fci_positive (fci_comp R next) (\x. E x a) w) <=>
  ?a. fci_positive (fci_live R next) (fci_positive R (\x. E x a)) w
Proof simp[fci_positive_compose]
QED

Theorem fci_descends_compose:
  fci_descends R P Q /\ fci_descends (fci_live R next) Q final ==>
  fci_descends (fci_comp R next) P final
Proof simp[fci_descends_def,fci_live_def,fci_image_def,fci_comp_def] >> metis_tac[]
QED

Theorem fci_staged_descent:
  fci_descends (fci_comp R next) P Q <=>
  fci_uniform (fci_active R next) P /\ fci_descends (fci_live R next) (fci_may R P) Q
Proof
  simp[fci_descends_def,fci_uniform_def,fci_active_def,fci_live_def,fci_may_def,fci_image_def,fci_comp_def] >>
  metis_tac[]
QED

Theorem fci_factor_uniform:
  fci_descends R P Q ==> fci_uniform R P
Proof simp[fci_descends_def,fci_uniform_def] >> metis_tac[]
QED

Theorem fci_staged_uniform:
  fci_uniform (fci_comp R next) P <=>
  fci_uniform (fci_active R next) P /\ fci_uniform (fci_live R next) (fci_may R P)
Proof
  eq_tac >> strip_tac
  >- (`fci_descends (fci_comp R next) P (fci_may (fci_comp R next) P)` by metis_tac[fci_descends_may] >>
      fs[fci_staged_descent] >> metis_tac[fci_factor_uniform]) >>
  `fci_descends (fci_live R next) (fci_may R P) (fci_may (fci_live R next) (fci_may R P))`
    by metis_tac[fci_descends_may] >>
  metis_tac[fci_staged_descent,fci_factor_uniform]
QED

(* Growing an old fiber requires agreement at inherited checkpoints and
   uniformity at entirely new ones. No constraint arises between disjoint views. *)
Theorem fci_growth:
  fci_uniform (\x v. R x v \/ born x v) P <=>
  fci_uniform R P /\ fci_uniform born P /\ !v x y. R x v /\ born y v ==> (P x <=> P y)
Proof simp[fci_uniform_def] >> metis_tac[]
QED

Theorem fci_growth_preserves:
  fci_descends R P Q ==>
  ((?Q'. fci_descends (\x v. R x v \/ born x v) P Q' /\
      !v. fci_image R v ==> (Q' v <=> Q v)) <=>
   fci_uniform born P /\ !v y. fci_image R v /\ born y v ==> (P y <=> Q v))
Proof
  strip_tac >> eq_tac >> strip_tac
  >- (fs[fci_descends_def,fci_uniform_def,fci_image_def] >> metis_tac[]) >>
  qexists_tac `fci_may (\x v. R x v \/ born x v) P` >>
  simp[fci_descends_may,fci_growth] >>
  fs[fci_descends_def,fci_uniform_def,fci_may_def,fci_image_def] >> metis_tac[]
QED
