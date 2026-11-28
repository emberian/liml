Theory dynamicPolicyTable
Ancestors dynamicPolicyPlay dynamicPolicyCollision scopedInteractionDescent alist list pair sum option combin

(* Thread the unvisited suffix through the opponent branches. The resident
   contributes its current history and only the successor its action takes. *)
Definition dpt_collect_def:
  dpt_collect a (GStop leaf) hist tail = tail /\
  dpt_collect a (GResident l r) hist tail =
    hist::(if a hist then dpt_collect a r (T::hist) tail
                     else dpt_collect a l (F::hist) tail) /\
  dpt_collect a (GOpponent l r) hist tail =
    dpt_collect a l (F::hist) (dpt_collect a r (T::hist) tail)
End

Theorem dpt_collect_exact:
  !game hist tail h. MEM h (dpt_collect a game hist tail) <=>
                     dpp_reach a game hist h \/ MEM h tail
Proof
  Induct >> simp[dpt_collect_def,dpp_reach_def] >>
  rpt gen_tac >> TRY (IF_CASES_TAC >> simp[]) >> metis_tac[]
QED

(* Each entry holds an observation, the old action, and its concrete
   history. Both observation programs are evaluated once per visited row.
   FIND searches only the remaining suffix and never builds pairs of rows. *)
Definition dpt_clash_def:
  dpt_clash [] = NONE /\
  dpt_clash ((v,a,h)::rest) =
    case FIND (λ(w,b,k). v = w /\ a <> b) rest of
      NONE => dpt_clash rest
    | SOME (w,b,k) => SOME (h,k)
End

Triviality dpt_find_none:
  !xs. FIND pred xs = NONE <=> !v. MEM v xs ==> ~pred v
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED
Triviality dpt_find_some:
  !xs v. FIND pred xs = SOME v ==> MEM v xs /\ pred v
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem dpt_clash_some:
  !xs h k. dpt_clash xs = SOME (h,k) ==>
    ?v a b. MEM (v,a,h) xs /\ MEM (v,b,k) xs /\ a <> b
Proof
  Induct >> simp[dpt_clash_def] >> qx_gen_tac `row` >> PairCases_on `row` >> rpt gen_tac >>
  simp[dpt_clash_def] >> BasicProvers.every_case_tac >> gvs[] >>
  imp_res_tac dpt_find_some >> gvs[] >> metis_tac[]
QED

Theorem dpt_clash_none:
  !xs. dpt_clash xs = NONE <=>
       !v a h b k. MEM (v,a,h) xs /\ MEM (v,b,k) xs ==> a = b
Proof
  Induct >> simp[dpt_clash_def] >> qx_gen_tac `row` >> PairCases_on `row` >>
  simp[dpt_clash_def] >> BasicProvers.every_case_tac >>
  imp_res_tac dpt_find_some >> gvs[dpt_find_none,FORALL_PROD] >> metis_tac[]
QED

Definition dpt_rows_def:
  dpt_rows v p u game hist =
    MAP (λh. (u h,p (v h),h)) (dpt_collect (p o v) game hist [])
End

Theorem dpt_rows_exact:
  MEM (k,a,h) (dpt_rows v p u game hist) <=>
  dpp_reach (p o v) game hist h /\ k = u h /\ a = p (v h)
Proof simp[dpt_rows_def,MEM_MAP,dpt_collect_exact] >> metis_tac[]
QED

(* Keep one binding per observation, retaining its first occurrence. *)
Definition dpt_unique_def:
  dpt_unique [] = [] /\
  dpt_unique ((k,a)::xs) = (k,a)::ADELKEY k (dpt_unique xs)
End

Theorem dpt_unique_lookup[simp]:
  !xs k. ALOOKUP (dpt_unique xs) k = ALOOKUP xs k
Proof Induct >> simp[dpt_unique_def,FORALL_PROD,ALOOKUP_def,ALOOKUP_ADELKEY]
QED

Triviality dpt_filter_keys:
  !xs. MAP FST (ADELKEY k xs) = FILTER (λx. x <> k) (MAP FST xs)
Proof
  simp[ADELKEY_def] >> Induct >> simp[FORALL_PROD] >> rw[] >> simp[]
QED

Theorem dpt_unique_keys[simp]:
  !xs. ALL_DISTINCT (MAP FST (dpt_unique xs))
Proof
  Induct >> simp[dpt_unique_def,FORALL_PROD,dpt_filter_keys,MEM_FILTER,FILTER_ALL_DISTINCT]
QED

Definition dpt_build_def:
  dpt_build v p u game hist =
    let rows = dpt_rows v p u game hist in
      case dpt_clash rows of
        SOME pair => INR pair
      | NONE => INL (dpt_unique (MAP (λ(k,a,h). (k,a)) rows))
End

Definition dpt_action_def:
  dpt_action default table k =
    case ALOOKUP table k of SOME a => a | NONE => default
End

Theorem dpt_clash_descends:
  dpt_clash (dpt_rows v p u game hist) = NONE <=>
  sid_descends (dpp_reach (p o v) game hist) u (p o v)
Proof
  simp[dpt_clash_none,dpt_rows_exact,sid_descends_def,o_DEF] >> metis_tac[]
QED

Theorem dpt_built_oracle:
  dpt_build v p u game hist = INL table ==>
  !h. dpp_reach (p o v) game hist h ==> ALOOKUP table (u h) = SOME (p (v h))
Proof
  rw[dpt_build_def] >> BasicProvers.every_case_tac >> gvs[] >>
  fs[dpt_clash_descends] >>
  `sid_descends (λh. MEM h (dpt_collect (p o v) game hist [])) u (p o v)`
    by (gvs[dpt_collect_exact,sid_descends_def] >> metis_tac[]) >>
  drule (iffLR sid_lookup_exact) >> disch_then (qspec_then `h` mp_tac) >>
  simp[sid_lookup_def,dpt_rows_def,dpt_collect_exact,MAP_MAP_o,o_DEF]
QED

Theorem dpt_table_domain:
  dpt_build v p u game hist = INL table ==>
  ALL_DISTINCT (MAP FST table) /\
  (!k. ALOOKUP table k = NONE <=> ~?h. dpp_reach (p o v) game hist h /\ u h = k)
Proof
  simp[dpt_build_def] >> Cases_on `dpt_clash (dpt_rows v p u game hist)` >> simp[] >>
  strip_tac >> gvs[] >> simp[ALOOKUP_NONE,dpt_rows_def,MAP_MAP_o,o_DEF,MEM_MAP,FORALL_PROD,dpt_collect_exact] >>
  metis_tac[]
QED

Theorem dpt_table_replays:
  dpt_build v p u game hist = INL table ==>
  !enemy tr w r.
    dg_play v p enemy H game hist env s tr w r <=>
    dg_play u (dpt_action default table) enemy H game hist env s tr w r
Proof
  strip_tac >> irule dpp_play_transfer >> rpt strip_tac >>
  drule_all dpt_built_oracle >> simp[dpt_action_def]
QED

Theorem dpt_conflict_refutes:
  dpt_build v p u game hist = INR (h,k) ==>
  dpp_reach (p o v) game hist h /\ dpp_reach (p o v) game hist k /\
  u h = u k /\ p (v h) <> p (v k) /\
  ~?q. !enemy tr w r. dg_play v p enemy H game hist env s tr w r <=>
                       dg_play u q enemy H game hist env s tr w r
Proof
  PURE_REWRITE_TAC[GSYM dpp_play_exact] >> simp[dpt_build_def] >>
  Cases_on `dpt_clash (dpt_rows v p u game hist)` >> gvs[] >> strip_tac >> gvs[] >>
  imp_res_tac dpt_clash_some >> gvs[dpt_rows_exact] >> metis_tac[]
QED

(* A collision certificate uses actual histories even though both views
   have Boolean image and admit the same eight terminal traces. *)
Theorem dpt_projection_examples:
  dpt_build dpc_first I dpc_second dpc_game [] = INR ([F;F],[F;T]) /\
  dpt_build dpc_first I dpc_first dpc_game [] = INL [(F,F);(T,T)] /\
  dpt_build dpc_first (K T) dpc_second dpc_game [] = INL [(F,T);(T,T)]
Proof EVAL_TAC
QED
