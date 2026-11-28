Theory presentedClockMergeFibers
Ancestors presentedClockPartition presentedClockComponents list rich_list option pair arithmetic

(* Fixed labels enumerate classes in occurrence order. Filtering the original
   roster also keeps every physical member in that same order. *)
Definition pcmv_points_def:
  pcmv_points labels c =
    FILTER (λx. pcp_label labels x = c) (GENLIST I (LENGTH labels))
End
Definition pcmv_groups_def:
  pcmv_groups labels =
    FILTER (λc. pcp_label labels c = c) (GENLIST I (LENGTH labels))
End
Definition pcmv_seen_def:
  pcmv_seen (bits:num list) x = (x < LENGTH bits /\ EL x bits = 1)
End
Definition pcmv_visible_def:
  pcmv_visible bits members = FILTER (pcmv_seen bits) members
End
Definition pcmv_hidden_def:
  pcmv_hidden bits members = FILTER (λx. ~pcmv_seen bits x) members
End

(* Strict mode succeeds exactly when members agree. Every canonical class has
   a member, its own representative. *)
Definition pcmv_selection_def:
  pcmv_selection (mode:num) (seen:num list) (hidden:num list) =
    if mode = 0 then SOME (~NULL seen) else
    if mode = 1 then SOME (NULL hidden) else
    if mode = 2 /\ (NULL seen \/ NULL hidden) then SOME (~NULL seen) else NONE
End

Definition pcmv_split_def:
  pcmv_split bits members =
    case pcmv_visible bits members of [] => NONE | x::xs =>
    case pcmv_hidden bits members of [] => NONE | y::ys => SOME (x,y)
End
Definition pcmv_scan_def:
  pcmv_scan bits labels [] = NONE /\
  pcmv_scan bits labels (c::cs) =
    case pcmv_split bits (pcmv_points labels c) of
      NONE => pcmv_scan bits labels cs | SOME (x,y) => SOME (c,x,y)
End
Definition pcmv_mixed_def:
  pcmv_mixed bits labels = pcmv_scan bits labels (pcmv_groups labels)
End

Theorem pcmv_points_mem[simp]:
  MEM x (pcmv_points labels c) <=> x < LENGTH labels /\ pcp_label labels x = c
Proof simp[pcmv_points_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED
Theorem pcmv_groups_mem[simp]:
  MEM c (pcmv_groups labels) <=> c < LENGTH labels /\ pcp_label labels c = c
Proof simp[pcmv_groups_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED
Theorem pcmv_roster_distinct:
  ALL_DISTINCT (pcmv_groups labels) /\ ALL_DISTINCT (pcmv_points labels c)
Proof simp[pcmv_points_def,pcmv_groups_def,FILTER_ALL_DISTINCT,ALL_DISTINCT_GENLIST]
QED
Theorem pcmv_group_member:
  MEM c (pcmv_groups labels) ==> MEM c (pcmv_points labels c)
Proof simp[]
QED
Theorem pcmv_cover:
  pcp_canonical labels /\ x < LENGTH labels ==>
  MEM (pcp_label labels x) (pcmv_groups labels) /\
  MEM x (pcmv_points labels (pcp_label labels x)) /\
  pcp_label labels x <= x
Proof
  strip_tac >> `EL x labels <= x /\ EL (EL x labels) labels = EL x labels`
    by metis_tac[pcp_canonical_def] >>
  `EL x labels < LENGTH labels` by decide_tac >> simp[pcp_label_def]
QED
Theorem pcmv_groups_exact:
  pcp_canonical labels ==>
  (MEM c (pcmv_groups labels) <=> ?x. MEM x (pcmv_points labels c))
Proof metis_tac[pcmv_cover,pcmv_group_member,pcmv_points_mem]
QED
Theorem pcmv_least:
  pcp_canonical labels /\ MEM x (pcmv_points labels c) ==> c <= x
Proof metis_tac[pcmv_points_mem,pcmv_cover]
QED

Theorem pcmv_visible_mem[simp]:
  MEM x (pcmv_visible bits xs) <=> MEM x xs /\ pcmv_seen bits x
Proof simp[pcmv_visible_def,MEM_FILTER] >> metis_tac[]
QED
Theorem pcmv_hidden_mem[simp]:
  MEM x (pcmv_hidden bits xs) <=> MEM x xs /\ ~pcmv_seen bits x
Proof simp[pcmv_hidden_def,MEM_FILTER] >> metis_tac[]
QED
Theorem pcmv_any_exact:
  pcmv_selection 0 (pcmv_visible bits xs) (pcmv_hidden bits xs) =
    SOME (EXISTS (pcmv_seen bits) xs)
Proof simp[pcmv_selection_def,pcmv_visible_def,NULL_FILTER,EXISTS_MEM] >> metis_tac[]
QED
Theorem pcmv_all_exact:
  pcmv_selection 1 (pcmv_visible bits xs) (pcmv_hidden bits xs) =
    SOME (EVERY (pcmv_seen bits) xs)
Proof simp[pcmv_selection_def,pcmv_hidden_def,NULL_FILTER,EVERY_MEM]
QED
Theorem pcmv_strict_exact:
  pcmv_selection 2 (pcmv_visible bits xs) (pcmv_hidden bits xs) =
    if (!x y. MEM x xs /\ MEM y xs ==> pcmv_seen bits x = pcmv_seen bits y)
    then SOME (EXISTS (pcmv_seen bits) xs) else NONE
Proof simp[pcmv_selection_def,pcmv_visible_def,pcmv_hidden_def,NULL_FILTER,EXISTS_MEM] >>
  rw[] >> metis_tac[]
QED

Theorem pcmv_split_some:
  pcmv_split bits xs = SOME (x,y) <=>
    (?vs. pcmv_visible bits xs = x::vs) /\ (?hs. pcmv_hidden bits xs = y::hs)
Proof
  Cases_on `pcmv_visible bits xs` >> Cases_on `pcmv_hidden bits xs` >>
  simp[pcmv_split_def,EQ_SYM_EQ]
QED
Theorem pcmv_split_none:
  pcmv_split bits xs = NONE <=>
  !x y. MEM x xs /\ MEM y xs ==> pcmv_seen bits x = pcmv_seen bits y
Proof
  `pcmv_split bits xs = NONE <=> NULL (pcmv_visible bits xs) \/ NULL (pcmv_hidden bits xs)`
    by (Cases_on `pcmv_visible bits xs` >> Cases_on `pcmv_hidden bits xs` >>
        simp[pcmv_split_def]) >>
  simp[pcmv_visible_def,pcmv_hidden_def,NULL_FILTER] >> metis_tac[]
QED

Theorem pcmv_scan_none:
  !cs. pcmv_scan bits labels cs = NONE <=>
       !c. MEM c cs ==> pcmv_split bits (pcmv_points labels c) = NONE
Proof
  Induct >> simp[pcmv_scan_def] >> gen_tac >> Cases_on `pcmv_split bits (pcmv_points labels h)` >>
  simp[] >- metis_tac[] >> PairCases_on `x` >> simp[] >> metis_tac[NOT_SOME_NONE]
QED
Theorem pcmv_scan_first:
  !cs. pcmv_scan bits labels cs = SOME (c,x,y) <=>
  ?before after. cs = before ++ c::after /\
    EVERY (λk. pcmv_split bits (pcmv_points labels k) = NONE) before /\
    pcmv_split bits (pcmv_points labels c) = SOME (x,y)
Proof
  Induct
  >- simp[pcmv_scan_def] >>
  gen_tac >> simp[pcmv_scan_def] >>
  Cases_on `pcmv_split bits (pcmv_points labels h)` >> simp[]
  >- (eq_tac >> strip_tac
      >- (qexistsl_tac [`h::before`,`after`] >> simp[]) >>
      Cases_on `before` >> gvs[] >> metis_tac[]) >>
  PairCases_on `x'` >> simp[] >> eq_tac >> strip_tac
  >- (gvs[] >> qexistsl_tac [`[]`,`cs`] >> simp[]) >>
  Cases_on `before` >> gvs[]
QED

Theorem pcmv_mixed_first:
  pcmv_mixed bits labels = SOME (c,x,y) <=>
  ?before after. pcmv_groups labels = before ++ c::after /\
    EVERY (λk. pcmv_split bits (pcmv_points labels k) = NONE) before /\
    (?vs. pcmv_visible bits (pcmv_points labels c) = x::vs) /\
    (?hs. pcmv_hidden bits (pcmv_points labels c) = y::hs)
Proof simp[pcmv_mixed_def,pcmv_scan_first,pcmv_split_some]
QED
Theorem pcmv_mixed_witness:
  pcmv_mixed bits labels = SOME (c,x,y) ==>
  MEM c (pcmv_groups labels) /\ x < LENGTH labels /\ y < LENGTH labels /\
  pcp_label labels x = c /\ pcp_label labels y = c /\
  pcmv_seen bits x /\ ~pcmv_seen bits y
Proof
  pure_rewrite_tac[pcmv_mixed_first] >> strip_tac >>
  `MEM c (pcmv_groups labels)` by metis_tac[MEM_APPEND,MEM] >>
  `MEM x (pcmv_visible bits (pcmv_points labels c)) /\
   MEM y (pcmv_hidden bits (pcmv_points labels c))` by metis_tac[MEM] >>
  metis_tac[pcmv_visible_mem,pcmv_hidden_mem,pcmv_points_mem]
QED
Theorem pcmv_mixed_none:
  pcp_canonical labels ==>
  (pcmv_mixed bits labels = NONE <=>
   !x y. x < LENGTH labels /\ y < LENGTH labels /\ pcp_label labels x = pcp_label labels y ==>
         pcmv_seen bits x = pcmv_seen bits y)
Proof
  simp[pcmv_mixed_def,pcmv_scan_none,pcmv_split_none] >> metis_tac[pcmv_cover,pcmv_groups_mem]
QED
Theorem pcmv_strict_obstruction:
  IS_SOME (pcmv_mixed bits labels) <=>
  ?c. MEM c (pcmv_groups labels) /\
    pcmv_selection 2 (pcmv_visible bits (pcmv_points labels c))
                     (pcmv_hidden bits (pcmv_points labels c)) = NONE
Proof
  simp[IS_SOME_EQ_NOT_NONE,pcmv_mixed_def,pcmv_scan_none,
       pcmv_strict_exact,pcmv_split_none] >> metis_tac[]
QED
