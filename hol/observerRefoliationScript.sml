Theory observerRefoliation
Ancestors fiberEvidence fiberComprehension list option pair pred_set

(* The source types of two readers may be entirely unrelated. The image
   contains observations, so adding a second source for a known reading
   introduces no additional predicate query about that reading. *)
Definition oro_support_def:
  oro_support read X = IMAGE read X
End

Definition oro_new_def:
  oro_new held target = target DIFF held
End

Theorem oro_readers:
  z IN oro_new (oro_support f X) (oro_support g Y) <=>
    (?y. y IN Y /\ g y = z) /\ !x. x IN X ==> f x <> z
Proof simp[oro_support_def,oro_new_def,IN_IMAGE] >> metis_tac[]
QED

(* The two adjoints of reindexing along a reader restricted to its reached
   domain: a missing preimage makes the left false and the right true. *)
Definition oro_pull_def:
  oro_pull f X Q = {x | x IN X /\ f x IN Q}
End
Definition oro_some_def:
  oro_some f X P = IMAGE f (X INTER P)
End
Definition oro_every_def:
  oro_every f X P = {z | !x. x IN X /\ f x = z ==> x IN P}
End

Theorem oro_adjoints:
  (oro_some f X P SUBSET Q <=> X INTER P SUBSET oro_pull f X Q) /\
  (oro_pull f X Q SUBSET P <=> Q SUBSET oro_every f X P)
Proof simp[oro_some_def,oro_every_def,oro_pull_def,SUBSET_DEF,IN_IMAGE] >> metis_tac[]
QED

Theorem oro_adjoint_support:
  oro_some f X UNIV = oro_support f X /\
  oro_every f X {} = COMPL (oro_support f X)
Proof simp[EXTENSION,oro_some_def,oro_every_def,oro_support_def,IN_IMAGE] >> metis_tac[]
QED

Theorem oro_quantify_readings:
  (fc_every (λc x. x IN X c) (λc x. f c x IN P) cut <=>
     oro_support (f cut) (X cut) SUBSET P) /\
  (fc_some (λc x. x IN X c) (λc x. f c x IN P) cut <=>
     ?z. z IN oro_support (f cut) (X cut) /\ z IN P)
Proof simp[fc_every_def,fc_some_def,oro_support_def,SUBSET_DEF,IN_IMAGE] >> metis_tac[]
QED

(* One-way transfers reverse between the two quantifiers. Each necessity
   has a separating predicate: the old image itself or a missing singleton. *)
Theorem oro_transfer:
  ((!P. A SUBSET P ==> B SUBSET P) <=> B SUBSET A) /\
  ((!P. (?z. z IN A /\ z IN P) ==> ?z. z IN B /\ z IN P) <=> A SUBSET B)
Proof
  conj_tac
  >- metis_tac[SUBSET_REFL,SUBSET_TRANS] >>
  eq_tac
  >- (rw[SUBSET_DEF] >> qpat_x_assum `!P. _` (qspec_then `{x}` mp_tac) >> simp[]) >>
  simp[SUBSET_DEF] >> metis_tac[]
QED

Theorem oro_mixed:
  let shared = A INTER B; gained = oro_new A B; lost = oro_new B A in
  (B SUBSET P <=> shared SUBSET P /\ gained SUBSET P) /\
  (A SUBSET P <=> shared SUBSET P /\ lost SUBSET P) /\
  ((?v. v IN B /\ v IN P) <=>
    (?v. v IN shared /\ v IN P) \/ (?v. v IN gained /\ v IN P))
Proof simp[LET_THM,oro_new_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem oro_positive_exact:
  A SUBSET P ==> (B SUBSET P <=> oro_new A B SUBSET P)
Proof simp[oro_new_def,SUBSET_DEF] >> metis_tac[]
QED

(* Decide survival of an individual assertion even when neither earlier
   truth nor earlier falsity is available as a hypothesis. A shared
   counterexample settles both universal tests; a shared witness settles
   both existential tests. Otherwise only the lost and gained parts matter. *)
Theorem oro_fixed_predicate:
  ((A SUBSET P <=> B SUBSET P) <=>
   (A INTER B SUBSET P ==>
     (oro_new B A SUBSET P <=> oro_new A B SUBSET P))) /\
  ((DISJOINT A P <=> DISJOINT B P) <=>
   (DISJOINT (A INTER B) P ==>
     (DISJOINT (oro_new B A) P <=> DISJOINT (oro_new A B) P)))
Proof simp[oro_new_def,SUBSET_DEF,DISJOINT_ALT] >> metis_tac[]
QED

Theorem oro_all_predicates:
  ((!P. A SUBSET P <=> B SUBSET P) <=> A = B) /\
  ((!P. (?x. x IN A /\ x IN P) <=> ?x. x IN B /\ x IN P) <=> A = B)
Proof
  conj_tac >> reverse eq_tac >- simp[] >> strip_tac >>
  metis_tac[oro_transfer,SUBSET_ANTISYM]
QED
Theorem oro_negative_exact:
  DISJOINT A P ==> (DISJOINT B P <=> DISJOINT (oro_new A B) P)
Proof simp[oro_new_def,DISJOINT_ALT] >> metis_tac[]
QED

(* Any proposed schedule testing D has the same verdict for every property
   already established on A exactly when it agrees off A. Repetition of
   known checks is harmless. For a disjoint schedule there is just one. *)
Theorem oro_all_schedules:
  (!P. A SUBSET P ==> (B SUBSET P <=> D SUBSET P)) <=>
  oro_new A D = oro_new A B
Proof
  eq_tac
  >- (strip_tac >>
      first_assum (qspec_then `A UNION B` mp_tac) >>
      first_x_assum (qspec_then `A UNION D` mp_tac) >>
      simp[oro_new_def] >> SET_TAC[]) >>
  simp[oro_new_def] >> SET_TAC[]
QED

Theorem oro_unique_unseen:
  DISJOINT D A ==>
  ((!P. A SUBSET P ==> (B SUBSET P <=> D SUBSET P)) <=> D = oro_new A B)
Proof simp[oro_all_schedules,oro_new_def] >> SET_TAC[]
QED

Theorem oro_essential_test:
  z IN oro_new A B ==>
  A SUBSET (UNIV DELETE z) /\ (oro_new A B DELETE z) SUBSET (UNIV DELETE z) /\
  ~(B SUBSET (UNIV DELETE z)) /\ DISJOINT A {z} /\ ~DISJOINT B {z}
Proof simp[oro_new_def] >> SET_TAC[]
QED

(* This obligation is a change of *readout*. A physically retained case
   may generate a new reading; a physical birth may instead be invisible. *)
Theorem oro_relabel_example:
  let src = [0n;1]; dst = [1n;2]; f = (λx:num. 4n); g = (λx:num. if x=1 then 7n else 4n) in
    oro_new (oro_support f (set src)) (oro_support g (set dst)) = {7} /\
    oro_new (oro_support g (set dst)) (oro_support f (set src)) = {} /\
    1 IN set src /\ 1 IN set dst /\ g 1 <> f 1 /\ g 2 = f 0
Proof simp[LET_THM,oro_support_def,oro_new_def,EXTENSION] >> metis_tac[]
QED
