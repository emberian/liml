Theory presentedClockMerge
Ancestors presentedClockGrowth presentedClockObservation observerSectionExtension fiberSections
          finiteObservationOrder list pair option pred_set combin alist

(* An entry has a physical target, a paid value, and its own proof origin. *)
Definition pcm_point_def: pcm_point (x,v,t) = x
End
Definition pcm_value_def: pcm_value (x,v,t) = v
End
Definition pcm_origin_def: pcm_origin (x,v,t) = t
End
Definition pcm_consistent_def:
  pcm_consistent key rows <=> pcg_consistent rows (key o pcm_point) pcm_value
End
Definition pcm_seed_def:
  pcm_seed key rows = pcg_seed rows (key o pcm_point) pcm_value
End
Definition pcm_forced_def:
  pcm_forced key rows = foo_first (MAP (key o pcm_point) rows)
End
Definition pcm_free_def:
  pcm_free key points rows = FILTER (λc. ~MEM c (pcm_forced key rows)) (foo_first (MAP key points))
End
Definition pcm_origins_def:
  pcm_origins key rows c = MAP pcm_origin (FILTER (λr. key (pcm_point r) = c) rows)
End

Theorem pcm_consistent_exact:
  pcm_consistent key rows <=>
  !r s. MEM r rows /\ MEM s rows /\ key (pcm_point r) = key (pcm_point s) ==> pcm_value r = pcm_value s
Proof simp[pcm_consistent_def,pcg_consistent_def]
QED
Theorem pcm_forced_mem:
  MEM c (pcm_forced key rows) <=> ?r. MEM r rows /\ key (pcm_point r) = c
Proof simp[pcm_forced_def,foo_first_mem,MEM_MAP] >> metis_tac[]
QED
Theorem pcm_forced_set:
  set (pcm_forced key rows) = IMAGE (key o pcm_point) (set rows)
Proof simp[pcm_forced_def,LIST_TO_SET_MAP]
QED
Theorem pcm_free_set:
  set (pcm_free key points rows) = IMAGE key (set points) DIFF set (pcm_forced key rows)
Proof simp[pcm_free_def,EXTENSION,MEM_FILTER,foo_first_mem,MEM_MAP,IN_IMAGE] >> metis_tac[]
QED
Theorem pcm_free_mem:
  MEM c (pcm_free key points rows) <=> MEM c (MAP key points) /\ ~MEM c (pcm_forced key rows)
Proof simp[pcm_free_def,MEM_FILTER,foo_first_mem] >> metis_tac[]
QED
Theorem pcm_distinct:
  ALL_DISTINCT (pcm_forced key rows) /\ ALL_DISTINCT (pcm_free key points rows)
Proof simp[pcm_forced_def,pcm_free_def,FILTER_ALL_DISTINCT]
QED
Theorem pcm_origins_mem:
  MEM t (pcm_origins key rows c) <=>
  ?r. MEM r rows /\ key (pcm_point r) = c /\ pcm_origin r = t
Proof simp[pcm_origins_def,MEM_MAP,MEM_FILTER] >> metis_tac[]
QED
Theorem pcm_origins_append:
  pcm_origins key (left ++ right) c = pcm_origins key left c ++ pcm_origins key right c
Proof simp[pcm_origins_def,FILTER_APPEND_DISTRIB]
QED
Theorem pcm_origins_empty:
  pcm_origins key rows c = [] <=> ~MEM c (pcm_forced key rows)
Proof simp[pcm_origins_def,FILTER_EQ_NIL,EVERY_MEM,pcm_forced_mem] >> metis_tac[]
QED
Theorem pcm_seed_none:
  pcm_seed key rows c = NONE <=> ~MEM c (pcm_forced key rows)
Proof simp[pcm_seed_def,pcg_seed_def,ALOOKUP_FAILS,MEM_MAP,pcm_forced_mem] >> metis_tac[]
QED
Theorem pcm_seed_exact:
  pcm_consistent key rows ==>
  (pcm_seed key rows c = SOME v <=> ?r. MEM r rows /\ key (pcm_point r) = c /\ pcm_value r = v)
Proof
  strip_tac >> eq_tac
  >- (simp[pcm_seed_def,pcg_seed_def] >> strip_tac >> drule ALOOKUP_MEM >> simp[MEM_MAP] >> metis_tac[]) >>
  strip_tac >> gvs[pcm_consistent_def,pcm_seed_def] >>
  drule_all pcg_seed_beta >> simp[]
QED

(* keys may be a declared list of class labels or the classes of the live roster.
   Both membership and agreement matter when an archived row names a class
   outside the receiving domain. The released record has exact finite domain. *)
Definition pcm_class_release_def:
  pcm_class_release key keys rows s <=> pcg_release rows keys (key o pcm_point) I pcm_value s
End
Definition pcm_release_def:
  pcm_release key points rows s <=> pcm_class_release key (MAP key points) rows s
End
Theorem pcm_release_rows:
  pcm_class_release key keys rows s <=> section_pi (set keys) (λc w. T) s /\
     !r. MEM r rows ==> s (key (pcm_point r)) = SOME (pcm_value r)
Proof simp[pcm_class_release_def,pcg_release_def,IMAGE_I]
QED
Triviality pcm_into:
  pcg_into rows keys (key o pcm_point) <=> set (pcm_forced key rows) SUBSET set keys
Proof simp[pcg_into_def,SUBSET_DEF,pcm_forced_mem] >> metis_tac[]
QED
Theorem pcm_class_release_exact:
  (?s. pcm_class_release key keys rows s) <=>
    set (pcm_forced key rows) SUBSET set keys /\ pcm_consistent key rows
Proof
  Cases_on `pcg_into rows keys (key o pcm_point)`
  >- (simp[pcm_class_release_def,pcg_release_exact,pcm_consistent_def,GSYM pcm_into]) >>
  fs[pcm_into] >> simp[pcm_release_rows,osx_section_cases] >>
  fs[SUBSET_DEF,pcm_forced_mem] >> metis_tac[NOT_NONE_SOME]
QED
Theorem pcm_presented_exact:
  (?s. pcm_release (pco_related points names f g rels) points rows s) <=>
   set (pcm_forced (pco_related points names f g rels) rows) SUBSET
        IMAGE (pco_related points names f g rels) (set points) /\
   !r t. MEM r rows /\ MEM t rows /\ pco_related points names f g rels (pcm_point r) (pcm_point t) ==>
         pcm_value r = pcm_value t
Proof simp[pcm_release_def,pcm_class_release_exact,pcm_consistent_exact,LIST_TO_SET_MAP,pco_class_eq]
QED

Theorem pcm_class_product:
  set (pcm_forced key rows) SUBSET set keys /\ pcm_consistent key rows ==>
  BIJ (osx_patch (set (pcm_forced key rows)) (pcm_seed key rows))
    (section_pi (set keys DIFF set (pcm_forced key rows)) (λc w. T))
    {s | pcm_class_release key keys rows s}
Proof
  strip_tac >> simp[pcm_class_release_def,pcm_forced_set,pcm_seed_def] >>
  irule (SIMP_RULE (srw_ss()) [IMAGE_I]
    (Q.ISPEC `I : 'label -> 'label` (Q.GEN `key` pcg_free_blocks))) >>
  fs[pcm_into,pcm_consistent_def]
QED
Theorem pcm_free_product:
  set (pcm_forced key rows) SUBSET IMAGE key (set points) /\ pcm_consistent key rows ==>
  BIJ (osx_patch (set (pcm_forced key rows)) (pcm_seed key rows))
    (section_pi (set (pcm_free key points rows)) (λc w. T))
    {s | pcm_release key points rows s}
Proof
  strip_tac >> rewrite_tac[pcm_release_def,pcm_free_set] >>
  `IMAGE key (set points) = set (MAP key points)` by simp[LIST_TO_SET_MAP] >>
  pop_assum SUBST1_TAC >> irule pcm_class_product >> simp[LIST_TO_SET_MAP]
QED

(* Each port is indexed by its branch. Selection happens in that branch's
   own roster. Carrying a row adds the branch and local point to its citation. *)
Definition pcm_collect_def:
  pcm_collect branches paid port = FLAT (MAP (λb.
    MAP (λ(x,v,t). (port b x,v,(b,x,t))) (paid b)) branches)
End
Definition pcm_scoped_def:
  pcm_scoped branches paid local_ok port points <=> EVERY (λb.
    EVERY (λ(x,v,t). local_ok b x v t /\ MEM (port b x) points) (paid b)) branches
End
Theorem pcm_collect_mem:
  MEM (y,v,(b,x,t)) (pcm_collect branches paid port) <=>
    MEM b branches /\ MEM (x,v,t) (paid b) /\ y = port b x
Proof simp[pcm_collect_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,EXISTS_PROD] >> metis_tac[]
QED
Theorem pcm_scoped_exact:
  pcm_scoped branches paid local_ok port points <=>
  !y v b x t. MEM (y,v,(b,x,t)) (pcm_collect branches paid port) ==>
              local_ok b x v t /\ MEM y points
Proof simp[pcm_scoped_def,EVERY_MEM,FORALL_PROD,pcm_collect_mem] >> metis_tac[]
QED
Theorem pcm_scoped_into:
  pcm_scoped branches paid local_ok port points ==>
  set (pcm_forced key (pcm_collect branches paid port)) SUBSET IMAGE key (set points)
Proof
  simp[pcm_scoped_exact,SUBSET_DEF,pcm_forced_mem,IN_IMAGE,EXISTS_PROD,pcm_point_def] >> metis_tac[]
QED
Theorem pcm_branch_merge:
  pcm_scoped branches paid local_ok port points ==>
  ((?s. pcm_release key points (pcm_collect branches paid port) s) <=>
   !b x v t b' x' v' t'. MEM b branches /\ MEM b' branches /\
     MEM (x,v,t) (paid b) /\ MEM (x',v',t') (paid b') /\ key (port b x) = key (port b' x') ==> v = v')
Proof
  strip_tac >> `set (pcm_forced key (pcm_collect branches paid port)) SUBSET IMAGE key (set points)` by metis_tac[pcm_scoped_into] >>
  simp[pcm_release_def,pcm_class_release_exact,LIST_TO_SET_MAP,
                    pcm_consistent_exact,FORALL_PROD,pcm_collect_mem,pcm_point_def,pcm_value_def] >> metis_tac[]
QED

(* Keep all deposited citations. An explanation may also choose one of the
   actual origins per forced class, independently of all supplied free values. *)
Theorem pcm_paid_origin_exact:
  pcm_class_release key keys rows s ==>
  ((s c = SOME v /\ MEM t (pcm_origins key rows c)) <=>
    ?r. MEM r rows /\ key (pcm_point r) = c /\ pcm_value r = v /\ pcm_origin r = t)
Proof simp[pcm_release_rows,pcm_origins_mem] >> metis_tac[SOME_11]
QED

Definition pcm_origin_choices_def:
  pcm_origin_choices key rows = section_pi (set (pcm_forced key rows))
      (λc t. MEM t (pcm_origins key rows c))
End
Triviality pcm_first_mem:
  ((?t. oHD xs = SOME t /\ MEM t xs) <=> xs <> []) /\ (oHD xs = NONE <=> xs = [])
Proof Cases_on `xs` >> simp[]
QED
Theorem pcm_first_origins:
  pcm_origin_choices key rows (λc. oHD (pcm_origins key rows c))
Proof simp[pcm_origin_choices_def,osx_section_cases,pcm_first_mem,pcm_origins_empty]
QED
Triviality pcm_pair_bij:
  BIJ f A B ==> BIJ (λ(d,t). (f d,t)) (A CROSS C) (B CROSS C)
Proof simp[BIJ_DEF,INJ_DEF,SURJ_DEF,FORALL_PROD,EXISTS_PROD] >> metis_tac[]
QED
Theorem pcm_value_origin_product:
  set (pcm_forced key rows) SUBSET IMAGE key (set points) /\ pcm_consistent key rows ==>
  BIJ (λ(d,t). (osx_patch (set (pcm_forced key rows)) (pcm_seed key rows) d,t))
      (section_pi (set (pcm_free key points rows)) (λc w. T) CROSS pcm_origin_choices key rows)
      ({s | pcm_release key points rows s} CROSS pcm_origin_choices key rows)
Proof strip_tac >> irule pcm_pair_bij >> simp[pcm_free_product]
QED

Theorem pcm_empty:
  pcm_consistent key [] /\ pcm_seed key [] c = NONE /\ pcm_forced key [] = [] /\
  pcm_origins key [] c = [] /\ pcm_free key points [] = foo_first (MAP key points)
Proof simp[pcm_consistent_exact,pcm_seed_none,pcm_forced_def,pcm_origins_def,pcm_free_def]
QED
Theorem pcm_distinct_ports_example:
  let rows = pcm_collect [F;T;F] (λb. [(0n,5n,if b then 23n else 11n)])
             (λb x. if b then 8n else 7n);
      key = λx. if x < 9n then 0n else 1n in
    pcm_seed key rows 0 = SOME 5 /\ pcm_forced key rows = [0] /\
    pcm_free key [7;8;9] rows = [1] /\
    pcm_origins key rows 0 = [(F,0,11);(T,0,23);(F,0,11)]
Proof EVAL_TAC
QED
