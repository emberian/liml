Theory uniformStrategySpan
Ancestors
  uniformStrategyTransport uniformStrategy list pair combin

(* A refoliation can split an observation or merge several observations.
   Each recorded incidence transports precisely one old action prescription.
   An omitted incidence has no obligation in the target view. *)
Definition us_image_row_def:
  us_image_row (links:(num # num)list) (row:(num # num)list) =
    FLAT (MAP (λ(k,a). MAP (λz. (SND z,a)) (FILTER (λz. FST z = k) links)) row)
End

Theorem us_image_member:
  MEM (j,b) (us_image_row links row) <=>
    ?k. MEM (k,b) row /\ MEM (k,j) links
Proof
  Induct_on `row` >> simp[us_image_row_def] >>
  gen_tac >> PairCases_on `h` >> fs[us_image_row_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Definition us_span_regraft_def:
  us_span_regraft links saved added = us_product (MAP (us_image_row links) saved) added
End

Theorem us_span_regraft_exact:
  us_rows_hold f (us_span_regraft links saved added) <=>
    (?row. MEM row saved /\ us_matches f (us_image_row links row)) /\
    us_rows_hold f added
Proof
  simp[us_span_regraft_def,us_rows_hold_def,us_mem_product,MEM_MAP] >>
  metis_tac[us_merge_matches]
QED

Theorem us_incidence_obligations:
  us_matches f (us_image_row links row) <=>
    !k a j. MEM (k,a) row /\ MEM (k,j) links ==> f j = a
Proof
  simp[us_matches_def,EVERY_MEM,FORALL_PROD,us_image_member] >> metis_tac[]
QED

(* Every old-to-final obligation remembers an intermediate incidence. *)
Definition us_link_comp_def:
  us_link_comp (xs:(num # num)list) (ys:(num # num)list) =
    FLAT (MAP (λ(i,j). MAP (λz. (i,SND z)) (FILTER (λz. FST z = j) ys)) xs)
End

Theorem us_comp_member:
  MEM (i,k) (us_link_comp xs ys) <=> ?j. MEM (i,j) xs /\ MEM (j,k) ys
Proof
  Induct_on `xs` >> simp[us_link_comp_def] >>
  gen_tac >> PairCases_on `h` >> fs[us_link_comp_def,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Theorem us_image_comp:
  us_matches f (us_image_row ys (us_image_row xs row)) <=>
  us_matches f (us_image_row (us_link_comp xs ys) row)
Proof
  simp[us_incidence_obligations,us_image_member,us_comp_member] >> metis_tac[]
QED

Theorem us_put_members:
  us_put k a xs = SOME row ==>
  (MEM (j,b) row <=> (j = k /\ b = a) \/ MEM (j,b) xs)
Proof
  rw[us_put_def] >> fs[EVERY_MEM,FORALL_PROD,MEM_FILTER] >> metis_tac[]
QED

Theorem us_merge_members:
  !old middle row. us_merge old middle = SOME row ==>
    (MEM (j,b) row <=> MEM (j,b) old \/ MEM (j,b) middle)
Proof
  Induct >> simp[us_merge_def] >>
  gen_tac >> PairCases_on `h` >> rw[us_merge_def] >>
  Cases_on `us_put h0 h1 middle` >> gvs[] >> metis_tac[us_put_members]
QED

Theorem us_merge_possible:
  us_consistent middle ==>
  ((?row. us_merge old middle = SOME row) <=> us_no_collision I (old ++ middle))
Proof
  simp[us_observation_descent,us_matches_def,EVERY_APPEND] >>
  simp[GSYM us_matches_def] >>
  metis_tac[us_merge_matches,us_policy_extends,us_merge_consistent]
QED

(* A prior act may constrain two intermediate cuts, even if the final view
   erases them both. Keep the middle feasibility obligation for each
   individual pair of partial policies. Final constraints compose by
   ordinary relational image and retain the extra middle and final roots. *)
Theorem us_intermediate_cut:
  (!row. MEM row middle ==> us_consistent row) ==>
  (us_rows_hold f (us_span_regraft ys (us_span_regraft xs saved middle) last) <=>
   us_rows_hold f last /\
   ?x y. MEM x saved /\ MEM y middle /\
         us_no_collision I (us_image_row xs x ++ y) /\
         us_matches f (us_image_row (us_link_comp xs ys) x) /\
         us_matches f (us_image_row ys y))
Proof
  strip_tac >>
  simp[us_span_regraft_exact,us_span_regraft_def,us_mem_product,MEM_MAP] >>
  `!x y r. us_merge (us_image_row xs x) y = SOME r ==>
       (us_matches f (us_image_row ys r) <=>
        us_matches f (us_image_row (us_link_comp xs ys) x) /\
        us_matches f (us_image_row ys y))` by
    (rpt strip_tac >> simp[GSYM us_image_comp,us_incidence_obligations] >>
     metis_tac[us_merge_members]) >>
  metis_tac[us_merge_possible]
QED

Definition us_covered_def:
  us_covered links row <=>
    !k a. MEM (k,a) row ==> ?j. MEM (k,j) links
End

Theorem us_visible_agreement:
  us_covered links row /\ us_matches f (us_image_row links row) ==>
  us_no_collision I row
Proof
  simp[us_covered_def,us_incidence_obligations,us_no_collision_def] >> metis_tac[]
QED

Theorem us_covered_intermediate:
  us_consistent y /\ us_covered ys (us_image_row xs x ++ y) ==>
  (us_rows_hold f (us_span_regraft ys (us_span_regraft xs [x] [y]) last) <=>
   us_rows_hold f last /\ us_matches f (us_image_row (us_link_comp xs ys) x) /\
   us_matches f (us_image_row ys y))
Proof
  strip_tac >>
  `!u. MEM u [y] ==> us_consistent u` by simp[] >>
  drule us_intermediate_cut >> simp[] >>
  `us_matches f (us_image_row ys (us_image_row xs x ++ y)) <=>
   us_matches f (us_image_row (us_link_comp xs ys) x) /\
   us_matches f (us_image_row ys y)` by
    (simp[GSYM us_image_comp,us_incidence_obligations] >> metis_tac[]) >>
  metis_tac[us_visible_agreement]
QED

(* Erase every onward incidence. The target now accepts every observation
   policy when checked directly; an incompatible intermediate cut still
   bars every execution which actually passed through it. *)
Theorem us_erased_middle:
  us_consistent y /\ ~us_no_collision I (us_image_row xs x ++ y) ==>
  ~us_rows_hold f (us_span_regraft [] (us_span_regraft xs [x] [y]) [[]]) /\
  us_matches f (us_image_row (us_link_comp xs []) x) /\ us_matches f (us_image_row [] y)
Proof
  strip_tac >> `!u. MEM u [y] ==> us_consistent u` by simp[] >>
  drule us_intermediate_cut >> simp[us_incidence_obligations,us_comp_member]
QED
