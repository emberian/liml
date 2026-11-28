Theory presentedClockMergeView
Ancestors presentedClockMerge presentedClockPartition presentedClockPartitionWords presentedClockPermutation
          list rich_list pair pred_set option combin

(* A frustum is a predicate on occurrences, or a predicate on classes pulled
   back along a key. A port retains the paid occurrence and citation, even
   when the next port coalesces its image with another point. *)
Definition pcv_view_def:
  pcv_view visible rows = FILTER (λr. visible (pcm_point r)) rows
End
Definition pcv_carry_def:
  pcv_carry j (x,v,origin) = (j x,v,(x,origin))
End
Definition pcv_push_def:
  pcv_push j rows = MAP (pcv_carry j) rows
End
Definition pcv_back_def:
  pcv_back (y,v,x,origin) = (x,v,origin)
End
Theorem pcv_back_push:
  !rows. MAP pcv_back (pcv_push j rows) = rows
Proof Induct >> fs[pcv_push_def] >>
  gen_tac >> PairCases_on `h` >> simp[pcv_carry_def,pcv_back_def]
QED
Theorem pcv_push_inj[simp]:
  pcv_push j xs = pcv_push j ys <=> xs = ys
Proof metis_tac[pcv_back_push]
QED
Theorem pcv_pull_view:
  !rows. pcv_view dst (pcv_push j rows) = pcv_push j (pcv_view (dst o j) rows)
Proof Induct >> fs[pcv_view_def,pcv_push_def] >> gen_tac >> PairCases_on `h` >>
  simp[pcv_carry_def,pcm_point_def] >> rw[] >> simp[pcv_carry_def]
QED
Theorem pcv_commutes:
  pcv_push j (pcv_view src rows) = pcv_view dst (pcv_push j rows) <=>
  !r. MEM r rows ==> (src (pcm_point r) <=> dst (j (pcm_point r)))
Proof simp[pcv_pull_view,pcv_view_def,FILTER_EQ]
QED
Triviality pcv_comp:
  pcv_view a (pcv_view b rows) = pcv_view (λx. a x /\ b x) rows
Proof simp[pcv_view_def,FILTER_FILTER]
QED
Theorem pcv_staged:
  pcv_view dst (pcv_push k (pcv_view mid (pcv_push j (pcv_view src rows)))) =
  pcv_view dst (pcv_push k (pcv_push j rows)) <=>
  !r. MEM r rows /\ dst (k (j (pcm_point r))) ==>
      src (pcm_point r) /\ mid (j (pcm_point r))
Proof simp[pcv_pull_view,pcv_comp] >> simp[pcv_view_def,FILTER_EQ] >> metis_tac[]
QED

(* The missing occurrences remain full receipts in archive order, including
   multiplicity. They can carry different evidence for a single visible class. *)
Definition pcv_lost_def:
  pcv_lost src mid dst j k rows =
    pcv_view (λx. dst (k (j x)) /\ ~(src x /\ mid (j x))) rows
End
Theorem pcv_lost_exact:
  pcv_lost src mid dst j k rows = [] <=>
  pcv_view dst (pcv_push k (pcv_view mid (pcv_push j (pcv_view src rows)))) =
  pcv_view dst (pcv_push k (pcv_push j rows))
Proof once_rewrite_tac[pcv_staged] >> simp[pcv_lost_def,pcv_view_def,FILTER_EQ_NIL,EVERY_MEM] >>
  metis_tac[]
QED

(* Can ANY function of the saved frustum reconstruct the exact future paid
   history on every archived list? A hidden singleton and the empty archive
   are indistinguishable precisely in the obstructing direction. *)
Theorem pcv_recovery_exact:
  (?restore. !(rows:('a # 'v # 'proof) list).
    EVERY (λr. MEM (pcm_point r) roster) rows ==>
    restore (pcv_view src rows) = pcv_view dst (pcv_push j rows)) <=>
  !x. MEM x roster /\ dst (j x) ==> src x
Proof
  eq_tac >> strip_tac
  >- (rpt strip_tac >> CCONTR_TAC >>
      qpat_x_assum `!rows. _` (fn th =>
        mp_tac (Q.SPEC `[(x,ARB:'v,ARB:'proof)]` th) >>
        mp_tac (Q.SPEC `[]` th)) >>
      simp[pcv_push_def,pcv_carry_def,pcv_view_def,pcm_point_def]) >>
  qexists_tac `λrs. pcv_view dst (pcv_push j rs)` >>
  simp[pcv_pull_view,pcv_view_def,FILTER_FILTER,FILTER_EQ,EVERY_MEM] >> metis_tac[]
QED

(* Consistency splits cleanly at a class-saturated view. An occurrence-level
   viewport can separate different values carried by one crossing class. *)
Theorem pcv_consistency_split:
  pcm_consistent key rows <=>
  pcm_consistent key (pcv_view (vis o key) rows) /\
  pcm_consistent key (pcv_view (λx. ~vis (key x)) rows)
Proof simp[pcm_consistent_exact,pcv_view_def,MEM_FILTER] >> metis_tac[]
QED
Theorem pcv_visible_conflict:
  ~pcm_consistent key (pcv_view vis rows) <=>
  ?a b. MEM a rows /\ MEM b rows /\ vis (pcm_point a) /\ vis (pcm_point b) /\
        key (pcm_point a) = key (pcm_point b) /\ pcm_value a <> pcm_value b
Proof simp[pcm_consistent_exact,pcv_view_def,MEM_FILTER] >> metis_tac[]
QED

(* The branch and local occurrence remain in the collected origin. Filtering
   that origin reconstructs exactly the ordering of a per-branch frustum. *)
Definition pcv_branch_def:
  pcv_branch src (y,v,b,x,t) = src b x
End
Triviality pcv_collect_branch:
  !rs. MAP (λ(x,v,t). (j b x,v,b,x,t)) (pcv_view (src b) rs) =
       FILTER (pcv_branch src) (MAP (λ(x,v,t). (j b x,v,b,x,t)) rs)
Proof Induct >> fs[pcv_view_def] >> gen_tac >> PairCases_on `h` >>
  simp[pcv_branch_def,pcm_point_def] >> rw[] >> simp[]
QED
Theorem pcv_collect_before:
  !bs. pcm_collect bs (λb. pcv_view (src b) (paid b)) j =
       FILTER (pcv_branch src) (pcm_collect bs paid j)
Proof Induct >> fs[pcm_collect_def,FILTER_APPEND_DISTRIB,pcv_collect_branch]
QED
Theorem pcv_collect_commutes:
  pcm_collect bs (λb. pcv_view (src b) (paid b)) j = pcv_view dst (pcm_collect bs paid j) <=>
  !b x v t. MEM b bs /\ MEM (x,v,t) (paid b) ==> (src b x <=> dst (j b x))
Proof
  simp[pcv_collect_before,pcv_view_def,FILTER_EQ,FORALL_PROD,pcm_collect_mem,
       pcv_branch_def,pcm_point_def] >> metis_tac[]
QED

(* Classes still unpaid from the current view divide into classes that have
   a paid row in the full archive, and genuine external choices. *)
Definition pcv_debt_def:
  pcv_debt key points history known =
    FILTER (λc. MEM c (pcm_forced key history)) (pcm_free key points known)
End
Theorem pcv_debt_member:
  MEM c (pcv_debt key points history known) <=>
  MEM c (MAP key points) /\ MEM c (pcm_forced key history) /\ ~MEM c (pcm_forced key known)
Proof simp[pcv_debt_def,MEM_FILTER,pcm_free_def,finiteObservationOrderTheory.foo_first_mem] >>
  metis_tac[]
QED
Theorem pcv_external_partition:
  set known SUBSET set history ==>
  set (pcm_free key points known) =
     set (pcm_free key points history) UNION set (pcv_debt key points history known) /\
  DISJOINT (set (pcm_free key points history)) (set (pcv_debt key points history known))
Proof
  simp[EXTENSION,DISJOINT_DEF,pcm_free_def,MEM_FILTER,finiteObservationOrderTheory.foo_first_mem,
       pcv_debt_member,pcm_forced_mem,SUBSET_DEF] >> metis_tac[]
QED

Theorem pcv_coverage_exact:
  (!c. MEM c (MAP key points) /\ MEM c (pcm_forced key history) ==>
       MEM c (pcm_forced key (known ++ extra))) <=>
  !c. MEM c (pcv_debt key points history known) ==> MEM c (pcm_forced key extra)
Proof simp[pcv_debt_member,pcm_forced_mem] >> metis_tac[]
QED

Definition pcv_fetch_def:
  pcv_fetch key history [] = SOME [] /\
  pcv_fetch key history (c::cs) =
    OPTION_BIND (FIND (λr. key (pcm_point r) = c) history)
      (λr. OPTION_MAP (CONS r) (pcv_fetch key history cs))
End
Triviality pcv_find:
  !rows. IS_SOME (FIND P rows) <=> ?r. MEM r rows /\ P r
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Triviality pcv_find_key:
  IS_SOME (FIND (λr. key (pcm_point r) = c) history) <=> MEM c (pcm_forced key history)
Proof simp[pcv_find,pcm_forced_mem]
QED
Triviality pcv_pick_key:
  !rs. FIND (λr. key (pcm_point r) = c) rs = SOME x ==>
    MEM x rs /\ key (pcm_point x) = c
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED
Triviality pcv_bind_cons:
  IS_SOME (OPTION_BIND found (λr. OPTION_MAP (CONS r) rest)) <=>
    IS_SOME found /\ IS_SOME rest
Proof Cases_on `found` >> simp[IS_SOME_MAP]
QED
Theorem pcv_fetch_exists:
  !cs. IS_SOME (pcv_fetch key history cs) <=> EVERY (λc. MEM c (pcm_forced key history)) cs
Proof Induct >> simp[pcv_fetch_def,pcv_bind_cons,pcv_find_key]
QED
Theorem pcv_fetch_sound:
  !cs rows. pcv_fetch key history cs = SOME rows ==>
            MAP (key o pcm_point) rows = cs /\ set rows SUBSET set history
Proof
  Induct >> simp[pcv_fetch_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> imp_res_tac pcv_pick_key >> gvs[] >> metis_tac[]
QED
Theorem pcv_fetch_debt:
  ?rows. pcv_fetch key history (pcv_debt key points history known) = SOME rows /\
    MAP (key o pcm_point) rows = pcv_debt key points history known /\
    ALL_DISTINCT (MAP (key o pcm_point) rows) /\ set rows SUBSET set history
Proof
  `IS_SOME (pcv_fetch key history (pcv_debt key points history known))` by
    simp[pcv_fetch_exists,EVERY_MEM,pcv_debt_member] >>
  `ALL_DISTINCT (pcv_debt key points history known)` by
    simp[pcv_debt_def,FILTER_ALL_DISTINCT,pcm_distinct] >>
  metis_tac[IS_SOME_EXISTS,pcv_fetch_sound]
QED

(* A recited receipt may have a new origin. These two laws concern the key
   and value certified by it. The full origin history has the stronger
   commutation requirement above. *)
Definition pcv_backed_def:
  pcv_backed key rows archive <=> !r. MEM r rows ==>
    ?s. MEM s archive /\ key (pcm_point r) = key (pcm_point s) /\ pcm_value r = pcm_value s
End
Triviality pcv_backed_release:
  pcv_backed key rows archive /\ pcm_release key points archive release ==>
  pcm_release key points rows release
Proof simp[pcv_backed_def,pcm_release_def,pcm_release_rows] >> metis_tac[]
QED
Theorem pcv_restore_release:
  pcm_consistent key history /\
  (!r. MEM r history ==> MEM (key (pcm_point r)) (MAP key points)) /\
  pcv_backed key (known ++ extra) history /\
  (!c. MEM c (pcv_debt key points history known) ==> MEM c (pcm_forced key extra)) ==>
  (pcm_release key points (known ++ extra) release <=> pcm_release key points history release)
Proof
  strip_tac >>
  `!c. MEM c (MAP key points) /\ MEM c (pcm_forced key history) ==>
       MEM c (pcm_forced key (known ++ extra))` by metis_tac[pcv_coverage_exact] >>
  `pcv_backed key history (known ++ extra)`
    by (fs[pcv_backed_def,pcm_consistent_exact,pcm_forced_mem] >> metis_tac[]) >>
  metis_tac[pcv_backed_release]
QED

Theorem pcv_replay_release:
  pcm_consistent key history /\
  (!r. MEM r history ==> MEM (key (pcm_point r)) (MAP key points)) /\
  set known SUBSET set history ==>
  ?extra. pcv_fetch key history (pcv_debt key points history known) = SOME extra /\
    (!s. pcm_release key points (known ++ extra) s <=> pcm_release key points history s)
Proof
  strip_tac >>
  `?rows. pcv_fetch key history (pcv_debt key points history known) = SOME rows /\
          MAP (key o pcm_point) rows = pcv_debt key points history known /\
          ALL_DISTINCT (MAP (key o pcm_point) rows) /\ set rows SUBSET set history`
     by irule pcv_fetch_debt >>
  qexists_tac `rows` >> simp[] >> gen_tac >>
  irule pcv_restore_release >> simp[] >> conj_tac
  >- (qpat_x_assum `MAP _ rows = _` (fn th => rewrite_tac[GSYM th]) >>
      simp[pcm_forced_mem,MEM_MAP] >> metis_tac[]) >>
  fs[pcv_backed_def,SUBSET_DEF] >> metis_tac[]
QED

(* An alternative value makes an unpaid class observable in the release
   language. With Boolean predicates take alternate to be negation. *)
Triviality pcv_vary_free:
  pcm_release key points rows s /\ MEM c (pcm_free key points rows) ==>
  pcm_release key points rows (λd. if d = c then SOME w else s d)
Proof
  simp[pcm_free_mem,pcm_release_def,pcm_release_rows,observerSectionExtensionTheory.osx_section_cases,
       pcm_forced_mem] >> rpt strip_tac >> rw[] >> metis_tac[]
QED
Theorem pcv_release_debt_exact:
  (!v. (alternate:'v -> 'v) v <> v) /\ pcm_consistent key (history:('p # 'v # 'src) list) /\
  (!r. MEM r history ==> MEM (key (pcm_point r)) (MAP key points)) /\
  pcv_backed key (known ++ extra) history ==>
  ((!s. pcm_release key points (known ++ extra) s <=> pcm_release key points history s) <=>
   (!c. MEM c (pcv_debt key points history known) ==> MEM c (pcm_forced key extra)))
Proof
  strip_tac >> reverse eq_tac >- metis_tac[pcv_restore_release] >>
  strip_tac >> rpt strip_tac >> CCONTR_TAC >>
  `MEM c (pcm_free key points (known ++ extra))` by
    (fs[pcv_debt_member,pcm_free_mem,pcm_forced_mem] >> metis_tac[]) >>
  `?s. pcm_release key points history s` by
    (simp[pcm_release_def,pcm_class_release_exact,SUBSET_DEF,pcm_forced_mem] >> metis_tac[]) >>
  `?r. MEM r history /\ key (pcm_point r) = c` by (fs[pcv_debt_member,pcm_forced_mem] >> metis_tac[]) >>
  `pcm_release key points (known ++ extra) s` by metis_tac[] >>
  `pcm_release key points (known ++ extra)
     (λd. if d = c then SOME (alternate (pcm_value r)) else s d)` by
    (irule pcv_vary_free >> simp[]) >>
  `pcm_release key points history
     (λd. if d = c then SOME (alternate (pcm_value r)) else s d)` by metis_tac[] >>
  pop_assum (strip_assume_tac o REWRITE_RULE[pcm_release_def,pcm_release_rows]) >>
  first_x_assum (qspec_then `r` mp_tac) >> simp[]
QED

(* Two physical charts enumerate the same two orbits in opposite order.
   Representatives are the least local positions of their certified classes. *)
Definition pcv_pair_key_def:
  pcv_pair_key = pcp_label [0;0;2;2]
End

Definition pcv_block_port_def:
  pcv_block_port right x = if right then pcw_forward [[2;3;0;1]] 0 x else x
End

Theorem pcv_checked_block_swap:
  pcp_words_check 4 [[1;0;3;2]] [([],[0])] [0;0;2;2]
    [[0;1;0;0;0];[2;3;0;0;2]] /\
  pcw_actions 4 [[2;3;0;1]] /\
  EVERY (λx. pcv_block_port T (pcv_block_port T x) = x /\
    pcv_block_port T (pcw_forward [[1;0;3;2]] 0 x) =
    pcw_forward [[1;0;3;2]] 0 (pcv_block_port T x)) [0;1;2;3]
Proof EVAL_TAC
QED

Theorem pcv_crossed_local_keys:
  pcv_pair_key 2 = 2 /\ pcv_pair_key 3 = 2 /\
  pcv_pair_key (pcv_block_port F 2) = 2 /\ pcv_pair_key (pcv_block_port T 3) = 0 /\
  pcv_pair_key 0 = 0 /\ pcv_pair_key (pcv_block_port F 3) = 2 /\
  pcv_pair_key (pcv_block_port T 0) = 2 /\ pcv_block_port F 3 <> pcv_block_port T 0
Proof EVAL_TAC
QED

(* right_at is an occurrence in the right branch's own chart. Both sources
   carry a value and an independent citation before either port is applied. *)
Definition pcv_paid_pair_def:
  pcv_paid_pair (right_at:num) right =
    if right then [(right_at,23:num,902:num)] else [(3,17,701)]
End

Triviality pcv_two_values:
  pcm_consistent key [a;b] <=>
  (key (pcm_point a) = key (pcm_point b) ==> pcm_value a = pcm_value b)
Proof simp[pcm_consistent_exact] >> metis_tac[]
QED

Triviality pcv_one_value:
  pcm_consistent key [a]
Proof simp[pcm_consistent_exact]
QED

Triviality pcv_block_port_values:
  pcv_block_port F 3 = 3 /\ pcv_block_port T 3 = 1 /\ pcv_block_port T 0 = 2
Proof EVAL_TAC
QED

Theorem pcv_comparison_commutes_within_each_branch:
  EVERY (λb. EVERY (λx. EVERY (λy.
    (pcv_pair_key x = pcv_pair_key y <=>
     pcv_pair_key (pcv_block_port b x) = pcv_pair_key (pcv_block_port b y)))
    [0;1;2;3]) [0;1;2;3]) [F;T]
Proof EVAL_TAC
QED

(* Reading both labels in their own chart aliases unrelated payments;
   both values survive the push, with both original positions and citations. *)
Theorem pcv_false_local_conflict:
  ~pcm_consistent pcv_pair_key
     (pcm_collect [F;T] (pcv_paid_pair 3) (λb x. x)) /\
  pcm_consistent pcv_pair_key
     (pcm_collect [F;T] (pcv_paid_pair 3) pcv_block_port) /\
  pcm_collect [F;T] (pcv_paid_pair 3) pcv_block_port =
    [(3,17,(F,3,701));(1,23,(T,3,902))]
Proof simp[pcm_collect_def,pcv_paid_pair_def,pcv_two_values,pcm_point_def,pcm_value_def] >> EVAL_TAC
QED

(* Conversely the receiving positions here are distinct (3 and 2), share
   an orbit, and carry conflicting values. Culling to a single position in
   this orbit hides the conflict on both sides of the viewport boundary. *)
Theorem pcv_missed_local_conflict:
  pcm_consistent pcv_pair_key
    (pcm_collect [F;T] (pcv_paid_pair 0) (λb x. x)) /\
  (let rs = pcm_collect [F;T] (pcv_paid_pair 0) pcv_block_port in
    rs = [(3,17,(F,3,701));(2,23,(T,0,902))] /\
    ~pcm_consistent pcv_pair_key rs /\
    pcm_consistent pcv_pair_key (FILTER (λr. pcm_point r = 3) rs) /\
    pcm_consistent pcv_pair_key (FILTER (λr. pcm_point r <> 3) rs))
Proof simp[pcm_collect_def,pcv_paid_pair_def,pcv_two_values,pcv_one_value,
           pcm_point_def,pcm_value_def,LET_THM,pcv_block_port_values] >> EVAL_TAC
QED
