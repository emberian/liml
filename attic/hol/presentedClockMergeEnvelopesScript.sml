Theory presentedClockMergeEnvelopes
Ancestors
  presentedClockPartition presentedClockMergeFibers list option

(* The upper and lower observations of a class use the same mode and
   physical member list as the merge service. Uninhabited classes have
   false existential and true universal observations. *)
Definition pme_read_def:
  pme_read mode bits labels c =
    let members = pcmv_points labels c in
      pcmv_selection mode (pcmv_visible bits members) (pcmv_hidden bits members)
End

Theorem pme_upper:
  (pme_read 0 bits labels c = SOME T) <=>
  ?x. x < LENGTH labels /\ pcp_label labels x = c /\ pcmv_seen bits x
Proof simp[pme_read_def,pcmv_any_exact,EXISTS_MEM] >> metis_tac[pcmv_points_mem]
QED

Theorem pme_lower:
  (pme_read 1 bits labels c = SOME T) <=>
  !x. x < LENGTH labels /\ pcp_label labels x = c ==> pcmv_seen bits x
Proof simp[pme_read_def,pcmv_all_exact,EVERY_MEM] >> metis_tac[pcmv_points_mem]
QED

(* Pull any predicate on classes back to physical occurrences. It covers
   the original visibility exactly when it covers the existential image;
   it fits within the original visibility exactly when the universal image
   contains it. These laws quantify over every candidate class filter. *)
Theorem pme_upper_adjoint:
  (!x. x < LENGTH labels /\ pcmv_seen bits x ==> Q (pcp_label labels x)) <=>
  (!c. pme_read 0 bits labels c = SOME T ==> Q c)
Proof simp[pme_upper] >> metis_tac[]
QED

Theorem pme_lower_adjoint:
  (!x. x < LENGTH labels /\ Q (pcp_label labels x) ==> pcmv_seen bits x) <=>
  (!c. Q c ==> pme_read 1 bits labels c = SOME T)
Proof simp[pme_lower] >> metis_tac[]
QED

Triviality pme_local_strict:
  (shown <> [] \/ hidden <> []) ==>
  (pcmv_selection 2 shown hidden = SOME b <=>
   pcmv_selection 0 shown hidden = SOME b /\ pcmv_selection 1 shown hidden = SOME b)
Proof Cases_on `shown` >> Cases_on `hidden` >> Cases_on `b` >> simp[pcmv_selection_def]
QED

Theorem pme_strict_equal:
  x < LENGTH labels ==> !b.
  (pme_read 2 bits labels (pcp_label labels x) = SOME b <=>
   pme_read 0 bits labels (pcp_label labels x) = SOME b /\
   pme_read 1 bits labels (pcp_label labels x) = SOME b)
Proof
  strip_tac >> gen_tac >> simp[pme_read_def] >>
  irule pme_local_strict >>
  rw[pcmv_visible_def,pcmv_hidden_def,FILTER_EQ_NIL,EVERY_MEM] >>
  metis_tac[pcmv_points_mem]
QED

Theorem pme_strict_at_point:
  x < LENGTH labels ==>
  (pme_read 2 bits labels (pcp_label labels x) = SOME (pcmv_seen bits x) <=>
   !y. y < LENGTH labels /\ pcp_label labels y = pcp_label labels x ==>
       pcmv_seen bits y = pcmv_seen bits x)
Proof
  strip_tac >> simp[pme_strict_equal,pme_read_def,pcmv_any_exact,pcmv_all_exact,
                    EXISTS_MEM,EVERY_MEM,pcmv_points_mem] >>
  Cases_on `pcmv_seen bits x` >> simp[] >> metis_tac[]
QED

(* Existence of a total class filter realizing the supplied visibility can
   be decided with strict reads on represented classes alone. *)
Theorem pme_strict_factors:
  (!x. x < LENGTH labels ==>
      pme_read 2 bits labels (pcp_label labels x) = SOME (pcmv_seen bits x)) <=>
  ?Q. !x. x < LENGTH labels ==> Q (pcp_label labels x) = pcmv_seen bits x
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `λc. pme_read 0 bits labels c = SOME T` >>
      rpt strip_tac >> simp[pme_upper] >> metis_tac[pme_strict_at_point]) >>
  strip_tac >> rpt strip_tac >> simp[pme_strict_at_point] >> metis_tac[]
QED

(* For accepted partition certificates these observations quantify over
   the equation-generated clock relation itself, including signed suffixes. *)
Theorem pme_presented:
  pco_wf (GENLIST I n) ns f g rs /\ pcp_check n ns f g rs labels reasons edges /\ x < n ==>
  ((pme_read 0 bits labels (pcp_label labels x) = SOME T) <=>
    ?y. y < n /\ pco_related (GENLIST I n) ns f g rs x y /\ pcmv_seen bits y) /\
  ((pme_read 1 bits labels (pcp_label labels x) = SOME T) <=>
    !y. y < n /\ pco_related (GENLIST I n) ns f g rs x y ==> pcmv_seen bits y)
Proof
  strip_tac >>
  `pcp_prepared n ns f g rs labels reasons edges /\
   !u v. u < n /\ v < n ==> (EL u labels = EL v labels <=>
         pco_related (GENLIST I n) ns f g rs u v)`
    by metis_tac[pcp_check_characterization] >>
  `LENGTH labels = n` by metis_tac[pcp_prepared_shape] >>
  simp[pme_upper,pme_lower,pcp_label_def] >> metis_tac[]
QED

Theorem pme_obstruction_exact:
  pcp_canonical labels ==>
  (pcmv_mixed bits labels = NONE <=>
   ?Q. !x. x < LENGTH labels ==> Q (pcp_label labels x) = pcmv_seen bits x)
Proof
  strip_tac >> simp[pcmv_mixed_none,GSYM pme_strict_factors] >>
  metis_tac[pme_strict_at_point]
QED
