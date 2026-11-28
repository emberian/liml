Theory commonWitnessTableMap
Ancestors commonWitnessOptionMap receiptCells commonWitness list rich_list pair pred_set

(* A row of the map is indexed by the destination case. Its first field
   selects a source case by occurrence, and its vector sends each source
   option occurrence to the corresponding option in that destination.
   A table's own numeric case IDs are independent of these indices. *)
(* Enumerate the finite domain so the validator computes on closed tables. *)
Definition cwt_check_options_def:
  cwt_check_options (xs:num list) ys js <=>
    LENGTH js = LENGTH xs /\ EVERY (λi.
      EL i js < LENGTH ys /\ EL (EL i js) ys = EL i xs) (COUNT_LIST (LENGTH xs))
End

Theorem cwt_check_options_exact:
  cwt_check_options xs ys js <=> cwm_valid xs ys js
Proof simp[cwt_check_options_def,cwm_valid_def,EVERY_MEM,MEM_COUNT_LIST]
QED

Definition cwt_valid_def:
  cwt_valid (src:(num # num list) list) (dst:(num # num list) list)
            (f:(num # num list) list) <=>
    LENGTH f = LENGTH dst /\ EVERY (λj.
      FST (EL j f) < LENGTH src /\
      cwt_check_options (SND (EL (FST (EL j f)) src)) (SND (EL j dst)) (SND (EL j f)))
      (COUNT_LIST (LENGTH dst))
End

Theorem cwt_valid_exact:
  cwt_valid src dst f <=>
    LENGTH f = LENGTH dst /\ !j. j < LENGTH dst ==>
      FST (EL j f) < LENGTH src /\
      cwm_valid (SND (EL (FST (EL j f)) src)) (SND (EL j dst)) (SND (EL j f))
Proof simp[cwt_valid_def,cwt_check_options_exact,EVERY_MEM,MEM_COUNT_LIST]
QED

Definition cwt_id_def:
  cwt_id (rows:(num # num list) list) =
    GENLIST (λj. (j,cwm_id (SND (EL j rows)))) (LENGTH rows)
End

Definition cwt_comp_def:
  cwt_comp (f:(num # num list) list) (g:(num # num list) list) =
    MAP (λz. (FST (EL (FST z) f),cwm_comp (SND (EL (FST z) f)) (SND z))) g
End

Definition cwt_picks_def:
  cwt_picks (f:(num # num list) list) (ks:num list) =
    MAP (λz. EL (EL (FST z) ks) (SND z)) f
End

Theorem cwt_identity:
  cwt_valid rows rows (cwt_id rows)
Proof simp[cwt_valid_exact,cwt_id_def,cwm_identity]
QED

Theorem cwt_composes:
  cwt_valid src mid f /\ cwt_valid mid dst g ==> cwt_valid src dst (cwt_comp f g)
Proof
  simp[cwt_valid_exact,cwt_comp_def] >> rpt strip_tac >>
  `j < LENGTH g` by decide_tac >>
  simp[EL_MAP] >> metis_tac[cwm_composes]
QED

Theorem cwt_id_left:
  cwt_valid src dst f ==> cwt_comp (cwt_id src) f = f
Proof
  simp[cwt_valid_exact] >> strip_tac >>
  simp[LIST_EQ_REWRITE,cwt_comp_def] >> rpt strip_tac >>
  `x < LENGTH dst` by decide_tac >>
  first_x_assum (qspec_then `x` mp_tac) >>
  simp[EL_MAP,cwt_id_def] >> strip_tac >>
  metis_tac[cwm_id_left,PAIR]
QED

Theorem cwt_id_right:
  cwt_valid src dst f ==> cwt_comp f (cwt_id dst) = f
Proof
  simp[cwt_valid_exact] >> strip_tac >>
  simp[cwt_comp_def,cwt_id_def,LIST_EQ_REWRITE] >> rpt strip_tac >>
  `x < LENGTH dst` by decide_tac >>
  first_x_assum (qspec_then `x` mp_tac) >>
  simp[EL_MAP] >> strip_tac >> metis_tac[cwm_id_right,PAIR]
QED

Theorem cwt_comp_assoc:
  cwt_valid t0 t1 f /\ cwt_valid t1 t2 g /\ cwt_valid t2 t3 h ==>
  cwt_comp (cwt_comp f g) h = cwt_comp f (cwt_comp g h)
Proof
  simp[cwt_valid_exact] >> strip_tac >>
  simp[cwt_comp_def,LIST_EQ_REWRITE,MAP_MAP_o,combinTheory.o_DEF] >> rpt strip_tac >>
  `x < LENGTH t3` by decide_tac >>
  `FST (EL x h) < LENGTH t2` by metis_tac[] >>
  `FST (EL x h) < LENGTH g` by decide_tac >>
  simp[EL_MAP] >> metis_tac[cwm_comp_assoc]
QED

(* This is the same positional witness checker called by replay_frame.
   Duplicate options and duplicate case IDs retain their separate picks. *)
Theorem cwt_picks_exact:
  !ks rows. valid_picks w ks rows <=>
    LENGTH ks = LENGTH rows /\ !j. j < LENGTH rows ==>
      EL j ks < LENGTH (SND (EL j rows)) /\ EL (EL j ks) (SND (EL j rows)) = w
Proof
  Induct >> Cases_on `rows` >> simp[valid_picks_def] >> rpt gen_tac >>
  simp[Once arithmeticTheory.FORALL_NUM, SimpRHS] >> simp[] >> metis_tac[]
QED

Theorem cwt_transport:
  cwt_valid src dst f /\ valid_picks w ks src ==> valid_picks w (cwt_picks f ks) dst
Proof
  simp[cwt_valid_exact,cwt_picks_exact,cwt_picks_def] >> rpt strip_tac >>
  `j < LENGTH f` by decide_tac >>
  simp[EL_MAP] >> fs[cwm_valid_def] >> metis_tac[]
QED

Theorem cwt_picks_id:
  valid_picks w ks rows ==> cwt_picks (cwt_id rows) ks = ks
Proof
  simp[cwt_picks_exact,cwt_picks_def,cwt_id_def,LIST_EQ_REWRITE] >> rpt strip_tac >>
  simp[EL_MAP,cwm_id_def,EL_COUNT_LIST]
QED

Theorem cwt_picks_comp:
  cwt_valid src mid f /\ cwt_valid mid dst g /\ valid_picks w ks src ==>
    cwt_picks (cwt_comp f g) ks = cwt_picks g (cwt_picks f ks)
Proof
  simp[cwt_valid_exact,cwt_picks_exact,cwt_picks_def,cwt_comp_def,LIST_EQ_REWRITE,
       MAP_MAP_o,combinTheory.o_DEF] >> rpt strip_tac >>
  `x < LENGTH dst` by decide_tac >>
  `FST (EL x g) < LENGTH mid` by metis_tac[] >>
  `FST (EL x g) < LENGTH f` by decide_tac >>
  simp[EL_MAP,cwm_comp_def] >>
  `EL (FST (EL (FST (EL x g)) f)) ks < LENGTH (SND (EL (FST (EL x g)) f))`
    by metis_tac[cwm_valid_def] >>
  simp[EL_MAP]
QED

(* Infer one possible map by taking the first suitable source occurrence
   and the first matching option indices. Other supplied maps may retain
   different duplicate occurrences. The empty source yields an out-of-
   range sentinel which the checker rejects on any nonempty destination. *)
Definition cwt_choose_def:
  cwt_choose ([]:(num # num list) list) (ys:num list) = (0n,[]:num list) /\
  cwt_choose (row::rows) ys =
    if EVERY (λx. MEM x ys) (SND row) then (0,cwm_first (SND row) ys)
    else let chosen = cwt_choose rows ys in (SUC (FST chosen),SND chosen)
End

Theorem cwt_choose_exact:
  !src. (FST (cwt_choose src ys) < LENGTH src /\
         cwm_valid (SND (EL (FST (cwt_choose src ys)) src)) ys (SND (cwt_choose src ys))) <=>
    ?row. MEM row src /\ set (SND row) SUBSET set ys
Proof
  Induct >> simp[cwt_choose_def] >> gen_tac >>
  Cases_on `EVERY (λx. MEM x ys) (SND h)` >> simp[LET_THM] >>
  fs[EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF,cwm_first_exact,SUBSET_DEF] >> metis_tac[]
QED

Definition cwt_suggest_def:
  cwt_suggest src (dst:(num # num list) list) = MAP (λd. cwt_choose src (SND d)) dst
End

Theorem cwt_suggest_exact:
  cwt_valid src dst (cwt_suggest src dst) <=>
    !d. MEM d dst ==> ?s. MEM s src /\ set (SND s) SUBSET set (SND d)
Proof simp[cwt_valid_exact,cwt_suggest_def,EL_MAP,cwt_choose_exact] >> metis_tac[MEM_EL]
QED

Theorem cwt_exists:
  (?f. cwt_valid src dst f) <=>
    !d. MEM d dst ==> ?s. MEM s src /\ set (SND s) SUBSET set (SND d)
Proof
  reverse eq_tac >- metis_tac[cwt_suggest_exact] >>
  simp[cwt_valid_exact] >> rpt strip_tac >>
  `?j. j < LENGTH dst /\ EL j dst = d` by metis_tac[MEM_EL] >>
  first_x_assum (qspec_then `j` mp_tac) >> simp[] >> strip_tac >>
  qexists_tac `EL (FST (EL j f)) src` >>
  simp[SUBSET_DEF] >> metis_tac[MEM_EL,cwm_member]
QED

(* The two occurrences of 7 have different labels in the final trace of
   picks even though the rows were reordered, copied and renumbered. *)
Theorem cwt_duplicate_composite:
  let src = [(10n,[7n;7]);(11,[2;7])];
      mid = [(20n,[7n;2]);(21,[7;7;3])];
      dst = [(30n,[7n;3;7]);(31,[7;2]);(32,[7;7;3])];
      f = [(1n,[1n;0]);(0,[1;0])];
      g = [(1n,[2n;0;1]);(0,[0;1]);(1,[1;0;2])] in
    cwt_valid src mid f /\
    cwt_valid mid dst g /\
    cwt_picks (cwt_comp f g) [0;1] = [0;0;0] /\
    cwt_picks (cwt_comp f g) [1;1] = [2;0;1]
Proof EVAL_TAC
QED
