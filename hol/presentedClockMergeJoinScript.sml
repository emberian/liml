Theory presentedClockMergeJoin
Ancestors presentedClockMerge presentedClockPartition presentedClockDecision
  presentedClockObservation list pred_set pair option combin

(* A paid section is a graph of (target class, imposed value, citation).
   Graphs identify a repeated identical payment. A citation can contain the
   branch, local occurrence, and its proof, as provided by pcm_collect. *)
Definition pcj_graph_def:
  pcj_graph key rows c v origin ⇔ ∃r. MEM r rows ∧ key (pcm_point r) = c ∧
    pcm_value r = v ∧ pcm_origin r = origin
End

Definition pcj_sub_def:
  pcj_sub s t ⇔ ∀c v o'. s c v o' ⇒ t c v o'
End

Definition pcj_union_def:
  pcj_union s t c v o' ⇔ s c v o' ∨ t c v o'
End

Definition pcj_functional_def:
  pcj_functional s ⇔ ∀c v w a b. s c v a ∧ s c w b ⇒ v = w
End

Theorem pcj_consistent_iff:
  pcm_consistent key rows ⇔ pcj_functional (pcj_graph key rows)
Proof simp[pcm_consistent_exact,pcj_functional_def,pcj_graph_def] >> metis_tac[]
QED

Theorem pcj_core_section:
  pcm_consistent key rows ⇒
  (pcj_graph key rows c v a ⇔ pcm_seed key rows c = SOME v ∧ MEM a (pcm_origins key rows c))
Proof
  strip_tac >> simp[pcj_graph_def,pcm_seed_exact,pcm_origins_mem] >>
  fs[pcm_consistent_exact] >> metis_tac[]
QED

Theorem pcj_graph_append:
  pcj_graph key (xs ++ ys) = pcj_union (pcj_graph key xs) (pcj_graph key ys)
Proof simp[FUN_EQ_THM,pcj_union_def,pcj_graph_def] >> metis_tac[]
QED

(* The algebraic operation is partial: it returns a functional least
   upper bound, or NONE if no functional common extension exists. *)
Definition pcj_partial_def:
  pcj_partial s t = if pcj_functional (pcj_union s t) then SOME (pcj_union s t) else NONE
End

Theorem pcj_union_laws:
  (∀a b. pcj_union a b = pcj_union b a) ∧
  (∀a b c. pcj_union (pcj_union a b) c = pcj_union a (pcj_union b c)) ∧
  (∀a. pcj_union a a = a)
Proof simp[pcj_union_def,FUN_EQ_THM] >> metis_tac[]
QED

Triviality pcj_down:
  pcj_functional t ∧ pcj_sub s t ⇒ pcj_functional s
Proof simp[pcj_functional_def,pcj_sub_def] >> metis_tac[]
QED

Triviality pcj_union_upper:
  pcj_sub a (pcj_union a b) ∧ pcj_sub b (pcj_union a b)
Proof simp[pcj_sub_def,pcj_union_def]
QED

Theorem pcj_lub:
  pcj_partial s t = SOME u ⇔
  pcj_functional u ∧ pcj_sub s u ∧ pcj_sub t u ∧
  ∀w. pcj_functional w ∧ pcj_sub s w ∧ pcj_sub t w ⇒ pcj_sub u w
Proof
  eq_tac >-
    (rw[pcj_partial_def] >> gvs[] >> fs[pcj_sub_def,pcj_union_def] >> metis_tac[]) >>
  strip_tac >>
  `pcj_sub (pcj_union s t) u` by (fs[pcj_sub_def,pcj_union_def] >> metis_tac[]) >>
  `pcj_functional (pcj_union s t)` by metis_tac[pcj_down] >>
  `pcj_sub u (pcj_union s t)` by metis_tac[pcj_union_upper] >>
  simp[pcj_partial_def] >> fs[pcj_sub_def,FUN_EQ_THM] >> metis_tac[]
QED

Triviality pcj_three_down:
  pcj_functional (pcj_union a (pcj_union b c)) ⇒
  pcj_functional (pcj_union a b) ∧ pcj_functional (pcj_union b c)
Proof metis_tac[pcj_down,pcj_union_upper,pcj_union_laws]
QED

Theorem pcj_partial_commutes:
  pcj_partial a b = pcj_partial b a
Proof simp[pcj_partial_def] >> metis_tac[pcj_union_laws]
QED

Theorem pcj_partial_idempotent:
  pcj_partial a a = (if pcj_functional a then SOME a else NONE)
Proof simp[pcj_partial_def,pcj_union_laws]
QED

Theorem pcj_partial_associates:
  OPTION_BIND (pcj_partial a b) (λab. pcj_partial ab c) =
  OPTION_BIND (pcj_partial b c) (λbc. pcj_partial a bc)
Proof
  Cases_on `pcj_functional (pcj_union a (pcj_union b c))` >>
  simp[pcj_partial_def] >> BasicProvers.every_case_tac >> gvs[] >>
  metis_tac[pcj_three_down,pcj_union_laws]
QED

(* The diagnostic layer returns original rows. Its witness may depend on
   enumeration order. Its accepted graph and its rejection decision do not. *)
Definition pcj_disagrees_def:
  pcj_disagrees key x y ⇔ key (pcm_point x) = key (pcm_point y) ∧ pcm_value x ≠ pcm_value y
End

Definition pcj_witness_def:
  pcj_witness key [] = NONE ∧
  pcj_witness key (x::xs) =
    case FIND (pcj_disagrees key x) xs of
      NONE => pcj_witness key xs | SOME y => SOME (x,y)
End

Triviality pcj_find_none:
  ∀xs. FIND P xs = NONE ⇔ ∀x. MEM x xs ⇒ ¬P x
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality pcj_find_some:
  ∀xs y. FIND P xs = SOME y ⇒ MEM y xs ∧ P y
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Triviality pcj_cons:
  pcm_consistent key (h::xs) ⇔
    pcm_consistent key xs ∧ ∀y. MEM y xs ⇒ ¬pcj_disagrees key h y
Proof simp[pcm_consistent_exact,pcj_disagrees_def] >> metis_tac[]
QED

Theorem pcj_witness_none:
  ∀xs. pcj_witness key xs = NONE ⇔ pcm_consistent key xs
Proof
  Induct >- simp[pcj_witness_def,pcm_consistent_exact] >>
  gen_tac >>
  `(FIND (pcj_disagrees key h) xs = NONE) ⇔ ∀y. MEM y xs ⇒ ¬pcj_disagrees key h y`
    by rewrite_tac[pcj_find_none] >>
  Cases_on `FIND (pcj_disagrees key h) xs` >> gvs[pcj_cons,pcj_witness_def] >> metis_tac[]
QED

Theorem pcj_witness_pair:
  ∀xs a b. pcj_witness key xs = SOME (a,b) ⇒
  MEM a xs ∧ MEM b xs ∧ pcj_disagrees key a b
Proof
  Induct >- simp[pcj_witness_def] >>
  rpt gen_tac >> Cases_on `FIND (pcj_disagrees key h) xs` >>
  simp[pcj_witness_def] >> rpt strip_tac >> gvs[] >> metis_tac[pcj_find_some]
QED

(* Returned rows remain executable data. Their semantic graph determines
   the section; the list itself does not require an ordering on citations. *)
Definition pcj_merge_def:
  pcj_merge key inputs =
    let rows = FLAT inputs in
    case pcj_witness key rows of NONE => INR (nub rows) | SOME pair => INL pair
End

Theorem pcj_merge_success:
  pcj_merge key inputs = INR out ⇔ pcm_consistent key (FLAT inputs) ∧ out = nub (FLAT inputs)
Proof
  simp[pcj_merge_def,LET_THM] >> Cases_on `pcj_witness key (FLAT inputs)` >>
  gvs[GSYM pcj_witness_none] >> metis_tac[]
QED

Theorem pcj_origin_exact:
  pcj_merge key inputs = INR out ⇒
  (pcj_graph key out c v orig ⇔ ∃rs. MEM rs inputs ∧ pcj_graph key rs c v orig)
Proof simp[pcj_merge_success,pcj_graph_def,MEM_FLAT] >> metis_tac[]
QED

Theorem pcj_merge_conflict:
  pcj_merge key inputs = INL (a,b) ⇒
  (∃xs. MEM xs inputs ∧ MEM a xs) ∧ (∃ys. MEM ys inputs ∧ MEM b ys) ∧
  key (pcm_point a) = key (pcm_point b) ∧ pcm_value a ≠ pcm_value b
Proof
  simp[pcj_merge_def,LET_THM] >> Cases_on `pcj_witness key (FLAT inputs)` >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[pcj_witness_pair,MEM_FLAT,pcj_disagrees_def]
QED

Theorem pcj_merge_possible:
  (∃out. pcj_merge key inputs = INR out) ⇔
  ∃upper. pcj_functional upper ∧ ∀rs. MEM rs inputs ⇒ pcj_sub (pcj_graph key rs) upper
Proof
  simp[pcj_merge_success] >> eq_tac
  >- (strip_tac >> qexists_tac `pcj_graph key (FLAT inputs)` >>
      fs[pcj_consistent_iff,pcj_sub_def,pcj_graph_def,MEM_FLAT] >> metis_tac[]) >>
  strip_tac >> simp[pcj_consistent_iff] >> irule pcj_down >> qexists_tac `upper` >>
  fs[pcj_sub_def,pcj_graph_def,MEM_FLAT] >> metis_tac[]
QED

Theorem pcj_merge_least:
  pcj_merge key inputs = INR out ⇒
  pcj_functional (pcj_graph key out) ∧
  (∀upper. pcj_sub (pcj_graph key out) upper ⇔ ∀rs. MEM rs inputs ⇒ pcj_sub (pcj_graph key rs) upper)
Proof
  strip_tac >> conj_tac
  >- (gvs[pcj_merge_success,GSYM pcj_consistent_iff,pcm_consistent_exact,MEM_nub]) >>
  simp[pcj_sub_def] >> metis_tac[pcj_origin_exact]
QED

(* Reattaching the partial paid section to a total receiver section does
   not add constraints: a release satisfies the join iff it satisfies
   every constituent row and has exactly the declared domain. *)
Theorem pcj_releases:
  pcj_merge key inputs = INR out ⇒
  (pcm_class_release key keys out s ⇔
   section_pi (set keys) (λc w. T) s ∧
   ∀rs. MEM rs inputs ⇒ pcm_class_release key keys rs s)
Proof
  simp[pcj_merge_success,pcm_release_rows,MEM_FLAT,MEM_nub] >> metis_tac[]
QED

Triviality pcj_checked_keys:
  pco_wf (GENLIST I n) ns f g eqs ∧ pcp_check n ns f g eqs reps reasons edges ⇒
  ∀x y. x < n ∧ y < n ⇒
        (EL x reps = EL y reps ⇔ pco_related (GENLIST I n) ns f g eqs x = pco_related (GENLIST I n) ns f g eqs y)
Proof simp[pco_class_eq] >> metis_tac[pcp_check_characterization]
QED

(* The executable version compares natural representative labels. This
   theorem identifies the resulting membership/least-upper-bound property
   with the actual classes of the presented signed clock action. *)
Theorem pcj_certified_possible:
  pco_wf (GENLIST I n) ns f g eqs ∧ pcp_check n ns f g eqs reps reasons edges ∧
  EVERY (λr. pcm_point r < n) (FLAT inputs) ⇒
  ((∃out. pcj_merge (λx. EL x reps) inputs = INR out) ⇔
   ∃upper. pcj_functional upper ∧ ∀rs. MEM rs inputs ⇒
     pcj_sub (pcj_graph (pco_related (GENLIST I n) ns f g eqs) rs) upper)
Proof
  strip_tac >> rewrite_tac[GSYM pcj_merge_possible] >>
  simp[pcj_merge_success,pcm_consistent_exact] >>
  fs[EVERY_MEM] >> metis_tac[pcj_checked_keys]
QED

Theorem pcj_certified_reject:
  pco_wf (GENLIST I n) ns f g eqs ∧ pcp_check n ns f g eqs reps reasons edges ∧
  EVERY (λr. pcm_point r < n) (FLAT inputs) ∧ pcj_merge (λx. EL x reps) inputs = INL (a,b) ⇒
  (∃xs. MEM xs inputs ∧ MEM a xs) ∧ (∃ys. MEM ys inputs ∧ MEM b ys) ∧ pcm_value a ≠ pcm_value b ∧
  ∃cells. pcd_answer (GENLIST I n) (pcd_prepare (GENLIST I n) ns f g eqs) (pcm_point a) (pcm_point b) = SOME cells ∧
          pco_check (GENLIST I n) ns f g eqs (pcm_point a) cells = SOME (pcm_point b)
Proof
  strip_tac >> drule pcj_merge_conflict >> simp[] >> strip_tac >>
  `pco_related (GENLIST I n) ns f g eqs (pcm_point a) (pcm_point b)`
    by (fs[EVERY_MEM,MEM_FLAT] >> metis_tac[pcj_checked_keys,pco_class_eq]) >>
  simp[] >> metis_tac[pcd_answer_exact,pcd_decide_exact,pcd_decide_sound,IS_SOME_EXISTS]
QED

Theorem pcj_binary_refines:
  (case pcj_merge key [xs;ys] of INL pair => NONE | INR out => SOME (pcj_graph key out)) =
  pcj_partial (pcj_graph key xs) (pcj_graph key ys)
Proof
  Cases_on `pcj_merge key [xs;ys]` >>
  simp[pcj_partial_def,GSYM pcj_graph_append,GSYM pcj_consistent_iff] >-
    (strip_tac >>
     `∃out. pcj_merge key [xs;ys] = INR out` by simp[pcj_merge_success] >> gvs[]) >>
  gvs[pcj_merge_success,FUN_EQ_THM,pcj_graph_def,MEM_nub]
QED

Theorem pcj_branch_citation:
  pcj_merge key [pcm_collect branches paid port] = INR out ⇒
  (pcj_graph key out c v (b,x,t) ⇔
   MEM b branches ∧ MEM (x,v,t) (paid b) ∧ c = key (port b x))
Proof
  simp[pcj_merge_success,pcj_graph_def,MEM_nub,EXISTS_PROD,pcm_collect_mem,pcm_point_def,
       pcm_value_def,pcm_origin_def] >> metis_tac[]
QED

(* A vat may retain the paid result of a partially completed merge, then
   receive more branches. Only the first diagnostic and the enumeration
   of the successful rows are allowed to depend on the batching. *)
Definition pcj_observe_def:
  pcj_observe key inputs =
    case pcj_merge key inputs of INL pair => NONE | INR out => SOME (pcj_graph key out)
End

Theorem pcj_observe_exact:
  pcj_observe key inputs =
    if pcj_functional (pcj_graph key (FLAT inputs))
    then SOME (pcj_graph key (FLAT inputs)) else NONE
Proof
  Cases_on `pcj_merge key inputs` >>
  simp[pcj_observe_def,GSYM pcj_consistent_iff] >-
    (strip_tac >>
     `∃out. pcj_merge key inputs = INR out` by simp[pcj_merge_success] >> gvs[]) >>
  gvs[pcj_merge_success,FUN_EQ_THM,pcj_graph_def,MEM_nub]
QED

Theorem pcj_observe_rebatch:
  pcj_merge key ready = INR paid ⇒
    pcj_observe key (paid::later) = pcj_observe key (ready ++ later)
Proof
  strip_tac >>
  `pcj_graph key paid = pcj_graph key (FLAT ready)`
    by gvs[pcj_merge_success,FUN_EQ_THM,pcj_graph_def,MEM_nub] >>
  simp[pcj_observe_exact,FLAT_APPEND,pcj_graph_append]
QED

Theorem pcj_conflict_persists:
  pcj_merge key ready = INL witness ⇒ pcj_observe key (ready ++ later) = NONE
Proof
  strip_tac >> simp[pcj_observe_exact,GSYM pcj_consistent_iff] >>
  strip_tac >>
  `pcm_consistent key (FLAT ready)` by (fs[FLAT_APPEND,pcm_consistent_exact] >> metis_tac[]) >>
  `∃out. pcj_merge key ready = INR out` by simp[pcj_merge_success] >> gvs[]
QED
