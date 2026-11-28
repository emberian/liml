Theory dependentRepairSeam
Ancestors
  list pair option arithmetic rich_list combin alist

(* A donor includes whatever source scope, statement and proof its issuer
   exposes. A successful lift validates that particular donor at a slot and
   produces evidence in the fiber in which the next seam must act. *)
Definition ds_decode_def:
  ds_decode f [] = [] /\
  ds_decode f (d::ds) =
    case f d of NONE => ds_decode f ds | SOME w => w::ds_decode f ds
End

Definition ds_pool_def:
  ds_pool lift offers v = ds_decode (lift v) (offers v)
End

Definition ds_local_def:
  ds_local lift offers pin v w <=>
    MEM w (ds_pool lift offers v) /\ (pin v = NONE \/ pin v = SOME w)
End

Definition ds_ok_def:
  ds_ok nodes edges lift offers pin turn f <=>
    EVERY (λv. ds_local lift offers pin v (f v)) nodes /\
    EVERY (λ(s,e,t). turn s e t (f s) = SOME (f t)) edges
End

(* The anchor paths are part of the patch's finite routing data. Their
   validation uses the declared directed seams; additional edges can close
   cycles. Partial turn maps can express revocation or undefined transport. *)
Definition ds_route_def:
  ds_route edges v [] = SOME v /\
  ds_route edges v ((s,e,t)::tail) =
    if v = s /\ MEM (s,e,t) edges then ds_route edges t tail else NONE
End

Definition ds_follow_def:
  ds_follow turn [] w = SOME w /\
  ds_follow turn ((s,e,t)::tail) w =
    case turn s e t w of NONE => NONE | SOME u => ds_follow turn tail u
End

Definition ds_spans_def:
  ds_spans nodes edges root paths <=>
    MEM root nodes /\ paths root = [] /\
    EVERY (λv. ds_route edges root (paths v) = SOME v) nodes /\
    EVERY (λ(s,e,t). MEM s nodes /\ MEM t nodes) edges
End

Theorem ds_along:
  !path s t. ds_ok nodes edges lift offers pin turn f /\
             ds_route edges s path = SOME t ==>
             ds_follow turn path (f s) = SOME (f t)
Proof
  Induct >- simp[ds_route_def,ds_follow_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `s = h0` >> Cases_on `MEM (h0,h1,h2) edges` >>
  gvs[ds_route_def,ds_follow_def] >> strip_tac >>
  `turn h0 h1 h2 (f h0) = SOME (f h2)` by fs[ds_ok_def,EVERY_MEM,FORALL_PROD] >>
  simp[] >> metis_tac[]
QED

Theorem ds_forced:
  ds_spans nodes edges root paths /\ ds_ok nodes edges lift offers pin turn f /\ MEM v nodes ==>
  ds_follow turn (paths v) (f root) = SOME (f v)
Proof
  rw[ds_spans_def,EVERY_MEM] >> metis_tac[ds_along]
QED

Theorem ds_anchor_determines:
  ds_spans nodes edges root paths /\ ds_ok nodes edges lift offers pin turn f /\
  ds_ok nodes edges lift offers pin turn g ==>
  (f root = g root <=> !v. MEM v nodes ==> f v = g v)
Proof
  strip_tac >> eq_tac >- metis_tac[ds_forced,SOME_11] >>
  metis_tac[ds_spans_def]
QED

Datatype:
  ds_obligation = DSNode 'v | DSSeam ('v # 'e # 'v)
End

Definition ds_accepts_def:
  ds_accepts lift offers pin turn at (DSNode v) =
    (case at v of NONE => F | SOME w => ds_local lift offers pin v w) /\
  ds_accepts lift offers pin turn at (DSSeam (s,e,t)) =
    (case (at s,at t) of (SOME w,SOME u) => turn s e t w = SOME u | _ => F)
End

Definition ds_tests_def:
  ds_tests nodes edges = MAP DSNode nodes ++ MAP DSSeam edges
End

Definition ds_issue_def:
  ds_issue nodes edges lift offers pin turn paths w =
    FIND (λx. ~ds_accepts lift offers pin turn (λv. ds_follow turn (paths v) w) x)
         (ds_tests nodes edges)
End

Definition ds_roots_def:
  ds_roots nodes edges lift offers pin turn root paths =
    FILTER (λw. ds_issue nodes edges lift offers pin turn paths w = NONE)
           (ds_pool lift offers root)
End

Definition ds_result_def:
  ds_result turn paths w v = THE (ds_follow turn (paths v) w)
End

Triviality ds_no_failure:
  !xs. FIND (λx. ~P x) xs = NONE <=> EVERY P xs
Proof
  Induct >> simp[FIND_thm] >> gen_tac >> Cases_on `P h` >> simp[]
QED

Triviality ds_found_failure:
  !xs. FIND (λx. ~P x) xs = SOME bad ==> MEM bad xs /\ ~P bad
Proof
  Induct >> simp[FIND_thm] >> gen_tac >> Cases_on `P h` >> simp[] >> metis_tac[]
QED

Triviality ds_node_test:
  ds_accepts lift offers pin turn at (DSNode v) <=>
  ?w. at v = SOME w /\ ds_local lift offers pin v w
Proof
  Cases_on `at v` >> simp[ds_accepts_def]
QED

Triviality ds_seam_test:
  ds_accepts lift offers pin turn at (DSSeam (s,e,t)) <=>
  ?w u. at s = SOME w /\ at t = SOME u /\ turn s e t w = SOME u
Proof
  Cases_on `at s` >> Cases_on `at t` >> simp[ds_accepts_def]
QED

Theorem ds_issue_none:
  ds_issue nodes edges lift offers pin turn paths w = NONE <=>
    (!v. MEM v nodes ==> ?u. ds_follow turn (paths v) w = SOME u /\ ds_local lift offers pin v u) /\
    (!s e t. MEM (s,e,t) edges ==>
       ?x y. ds_follow turn (paths s) w = SOME x /\ ds_follow turn (paths t) w = SOME y /\
             turn s e t x = SOME y)
Proof
  pure_rewrite_tac[ds_issue_def,ds_no_failure,ds_tests_def,EVERY_APPEND,EVERY_MAP] >>
  simp[EVERY_MEM,FORALL_PROD,ds_node_test,ds_seam_test]
QED

Theorem ds_issue_some:
  ds_issue nodes edges lift offers pin turn paths w = SOME x ==>
  MEM x (ds_tests nodes edges) /\
  ~ds_accepts lift offers pin turn (λv. ds_follow turn (paths v) w) x
Proof
  simp[ds_issue_def] >> metis_tac[ds_found_failure]
QED

Theorem ds_rebuilt:
  ds_issue nodes edges lift offers pin turn paths w = NONE ==>
  ds_ok nodes edges lift offers pin turn (ds_result turn paths w)
Proof
  simp[ds_issue_none,ds_ok_def,EVERY_MEM,FORALL_PROD,ds_result_def] >>
  metis_tac[THE_DEF]
QED

Theorem ds_complete_audit:
  ds_spans nodes edges root paths /\ ds_ok nodes edges lift offers pin turn f ==>
  ds_issue nodes edges lift offers pin turn paths (f root) = NONE
Proof
  strip_tac >>
  `!v. MEM v nodes ==> ds_follow turn (paths v) (f root) = SOME (f v)`
     by metis_tac[ds_forced] >>
  fs[ds_ok_def,ds_spans_def,EVERY_MEM,FORALL_PROD] >>
  simp[ds_issue_none] >> metis_tac[]
QED

(* Only the anchor's finite choices are searched. A point of every other
   slot is forced along its route. The non-tree seams decide whether those
   forced values are a consistent assignment on the entire chart. *)
Theorem ds_solutions:
  ds_spans nodes edges root paths ==>
  (MEM w (ds_roots nodes edges lift offers pin turn root paths) <=>
     ?f. ds_ok nodes edges lift offers pin turn f /\ f root = w)
Proof
  strip_tac >> simp[ds_roots_def,MEM_FILTER] >> eq_tac
  >- (strip_tac >> qexists_tac `ds_result turn paths w` >>
      conj_tac >- metis_tac[ds_rebuilt] >>
      fs[ds_spans_def,ds_result_def,ds_follow_def]) >>
  disch_then (qx_choose_then `f` strip_assume_tac) >> gvs[] >>
  `MEM root nodes` by fs[ds_spans_def] >>
  `ds_local lift offers pin root (f root)` by fs[ds_ok_def,EVERY_MEM] >>
  fs[ds_local_def] >> metis_tac[ds_complete_audit]
QED

Theorem ds_exhausted:
  ds_spans nodes edges root paths ==>
  ((~?f. ds_ok nodes edges lift offers pin turn f) <=>
   !w. MEM w (ds_pool lift offers root) ==> ?x. ds_issue nodes edges lift offers pin turn paths w = SOME x)
Proof
  strip_tac >>
  `!w. (ds_issue nodes edges lift offers pin turn paths w = NONE /\
        MEM w (ds_pool lift offers root)) <=>
        ?f. ds_ok nodes edges lift offers pin turn f /\ f root = w`
  by (gen_tac >> drule ds_solutions >>
      disch_then (qspecl_then [`w`,`turn`,`pin`,`offers`,`lift`] mp_tac) >>
      simp[ds_roots_def,MEM_FILTER]) >>
  eq_tac
  >- (rpt strip_tac >> Cases_on `ds_issue nodes edges lift offers pin turn paths w` >>
      simp[] >> metis_tac[]) >>
  strip_tac >> disch_then (qx_choose_then `f` strip_assume_tac) >>
  first_x_assum (qspec_then `f root` mp_tac) >>
  qpat_x_assum `!w. _ <=> _` (qspec_then `f root` mp_tac) >>
  metis_tac[NOT_SOME_NONE]
QED

(* Refining a fiber or a cover need only audit the newly revealed slots
   and seams for each previously admissible root. *)
Theorem ds_append_audit:
  (ds_issue (xs ++ ys) (es ++ fs) lift offers pin turn paths w = NONE) <=>
   ds_issue xs es lift offers pin turn paths w = NONE /\
   ds_issue ys fs lift offers pin turn paths w = NONE
Proof
  simp[ds_issue_none,MEM_APPEND] >> metis_tac[]
QED

Triviality ds_filter_split:
  !l. (!x. R x <=> P x /\ Q x) ==> FILTER R l = FILTER Q (FILTER P l)
Proof
  Induct >> simp[] >> rw[] >> Cases_on `P h` >> Cases_on `Q h` >> simp[] >> metis_tac[]
QED

Theorem ds_grow:
  ds_roots (xs ++ ys) (es ++ fs) lift offers pin turn root paths =
  FILTER (λw. ds_issue ys fs lift offers pin turn paths w = NONE)
         (ds_roots xs es lift offers pin turn root paths)
Proof
  simp[ds_roots_def] >> irule ds_filter_split >> simp[ds_append_audit]
QED

Triviality ds_filter_same:
  !xs. (!x. MEM x xs ==> (P x <=> Q x)) ==> FILTER P xs = FILTER Q xs
Proof
  Induct >> simp[] >> rw[] >> Cases_on `P h` >> simp[] >> metis_tac[]
QED

Theorem ds_route_independent:
  ds_spans nodes edges root paths /\ ds_spans nodes edges root other ==>
  ds_roots nodes edges lift offers pin turn root paths =
  ds_roots nodes edges lift offers pin turn root other
Proof
  strip_tac >>
  `!w. MEM w (ds_roots nodes edges lift offers pin turn root paths) <=>
        MEM w (ds_roots nodes edges lift offers pin turn root other)`
    by metis_tac[ds_solutions] >>
  fs[ds_roots_def,MEM_FILTER] >> irule ds_filter_same >> metis_tac[]
QED

Definition ds_internal_def:
  ds_internal nodes edges <=> EVERY (λ(s,e,t). MEM s nodes /\ MEM t nodes) edges
End

Theorem ds_restrict_ok:
  ds_ok (u ++ v) (e ++ k) lift offers pin turn f <=>
  ds_ok u e lift offers pin turn f /\ ds_ok v k lift offers pin turn f
Proof
  simp[ds_ok_def] >> metis_tac[]
QED

Theorem ds_agree_on_slots:
  ds_internal nodes edges /\ ds_ok nodes edges lift offers pin turn f /\
  (!v. MEM v nodes ==> f v = g v) ==> ds_ok nodes edges lift offers pin turn g
Proof
  simp[ds_internal_def,ds_ok_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

(* Two locally validated patches can be joined along all their shared
   slots exactly when the two particular witnesses agree there. *)
Theorem ds_join:
  ds_internal u e /\ ds_internal v k /\
  ds_ok u e lift offers pin turn f /\ ds_ok v k lift offers pin turn g ==>
  ((?h. ds_ok (u ++ v) (e ++ k) lift offers pin turn h /\
        (!x. MEM x u ==> h x = f x) /\ (!x. MEM x v ==> h x = g x)) <=>
   (!x. MEM x u /\ MEM x v ==> f x = g x))
Proof
  strip_tac >> eq_tac >- metis_tac[] >>
  strip_tac >> qexists_tac `λx. if MEM x u then f x else g x` >>
  `!x. MEM x v ==> (if MEM x u then f x else g x) = g x` by (rw[] >> metis_tac[]) >>
  simp[ds_restrict_ok] >> conj_tac
  >- (irule ds_agree_on_slots >> simp[] >> qexists_tac `f` >> simp[]) >>
  irule ds_agree_on_slots >> simp[] >> qexists_tac `g` >> simp[]
QED

(* Membership forgets which source supplied the projected chart witness.
   Recover that source by running the very same local decoding function. *)
Theorem ds_decode_mem:
  !ds w. MEM w (ds_decode f ds) <=>
         ?d. MEM d ds /\ f d = SOME w
Proof
  Induct >> simp[ds_decode_def] >> rpt gen_tac >>
  Cases_on `f h` >> simp[RIGHT_AND_OVER_OR,EXISTS_OR_THM,EQ_SYM_EQ]
QED

Theorem ds_pool_mem:
  MEM w (ds_pool lift offers v) <=>
  ?d. MEM d (offers v) /\ lift v d = SOME w
Proof simp[ds_pool_def,ds_decode_mem]
QED

Definition ds_sources_def:
  ds_sources lift offers v w = FILTER (\d. lift v d = SOME w) (offers v)
End

Definition ds_choose_def:
  ds_choose lift offers v w = FIND (\d. lift v d = SOME w) (offers v)
End

Triviality ds_first_source:
  !xs. FIND p xs = case FILTER p xs of [] => NONE | d::ds => SOME d
Proof
  Induct >> simp[FIND_thm] >> rw[]
QED

Theorem ds_choose_sources:
  ds_choose lift offers v w =
    case ds_sources lift offers v w of [] => NONE | d::ds => SOME d
Proof simp[ds_choose_def,ds_sources_def,ds_first_source]
QED

Theorem ds_sources_exact:
  MEM d (ds_sources lift offers v w) <=>
    MEM d (offers v) /\ lift v d = SOME w
Proof simp[ds_sources_def,MEM_FILTER,CONJ_COMM]
QED

Theorem ds_choose_exists:
  IS_SOME (ds_choose lift offers v w) <=> MEM w (ds_pool lift offers v)
Proof
  simp[ds_choose_sources,ds_pool_mem,GSYM ds_sources_exact] >>
  Cases_on `ds_sources lift offers v w` >> simp[] >> metis_tac[]
QED

Theorem ds_choose_origin:
  ds_choose lift offers v w = SOME d ==>
  MEM d (offers v) /\ lift v d = SOME w
Proof
  simp[ds_choose_sources,GSYM ds_sources_exact] >>
  Cases_on `ds_sources lift offers v w` >> simp[] >> metis_tac[]
QED

(* Enumerate the fiber over an entire target assignment. The result keeps
   original registration records (including their vat and provenance).
   Each output row retains its local node. Directions describe a finite
   list of slots; a graph assignment normally uses one slot per node. *)
Definition ds_donations_def:
  ds_donations lift offers [] = [[]] /\
  ds_donations lift offers ((v,w)::rest) =
    FLAT (MAP (\d. MAP (CONS (v,d)) (ds_donations lift offers rest))
              (ds_sources lift offers v w))
End

Definition ds_realizes_def:
  ds_realizes lift offers (v,w) (u,d) <=>
    u = v /\ MEM d (offers v) /\ lift v d = SOME w
End

Triviality ds_product_mem:
  !donors. MEM ds (FLAT (MAP (\d. MAP (CONS (v,d)) tails) donors)) <=>
           ?d t. MEM d donors /\ MEM t tails /\ ds = (v,d)::t
Proof
  Induct >> simp[MEM_MAP,RIGHT_AND_OVER_OR,EXISTS_OR_THM] >> metis_tac[]
QED

Theorem ds_donations_exact:
  !xs ds. MEM ds (ds_donations lift offers xs) <=>
          LIST_REL (ds_realizes lift offers) xs ds
Proof
  Induct >> simp[ds_donations_def] >> rpt gen_tac >>
  Cases_on `h` >> Cases_on `ds` >>
  simp[ds_donations_def,ds_product_mem,ds_sources_exact] >>
  Cases_on `h` >> simp[ds_realizes_def,EQ_SYM_EQ] >> metis_tac[]
QED

(* Fetch one assignment directly, without building the full product of
   candidate rows. One failed lookup leaves the assignment unresolved. *)
Definition ds_fill_def:
  ds_fill lift offers [] = SOME [] /\
  ds_fill lift offers ((v,w)::rest) =
    case ds_choose lift offers v w of
      NONE => NONE
    | SOME d => OPTION_MAP (CONS (v,d)) (ds_fill lift offers rest)
End

Theorem ds_fill_exists:
  !xs. IS_SOME (ds_fill lift offers xs) <=>
       EVERY (\(v,w). MEM w (ds_pool lift offers v)) xs
Proof
  Induct >> simp[ds_fill_def] >> Cases_on `h` >>
  simp[ds_fill_def,GSYM ds_choose_exists] >>
  Cases_on `ds_choose lift offers q r` >> simp[] >>
  Cases_on `ds_fill lift offers xs` >> fs[ds_choose_exists]
QED

Theorem ds_fill_sound:
  !xs ds. ds_fill lift offers xs = SOME ds ==>
          LIST_REL (ds_realizes lift offers) xs ds
Proof
  Induct >> simp[ds_fill_def] >> rpt gen_tac >> Cases_on `h` >>
  Cases_on `ds_choose lift offers q r` >> simp[ds_fill_def] >>
  Cases_on `ds_fill lift offers xs` >> simp[] >> strip_tac >> gvs[ds_realizes_def] >>
  imp_res_tac ds_choose_origin >> simp[]
QED

Theorem ds_fill_complete:
  IS_SOME (ds_fill lift offers xs) <=> ds_donations lift offers xs <> []
Proof
  simp[ds_fill_exists] >> Induct_on `xs` >> simp[ds_donations_def] >>
  Cases_on `h` >>
  simp[ds_donations_def,FLAT_EQ_NIL,EVERY_MAP,ds_pool_mem,GSYM ds_sources_exact] >>
  Cases_on `ds_sources lift offers q r` >> simp[] >> metis_tac[]
QED

(* Reify a surviving section as fetchable registrations at its own slots.
   The successful result includes the root and each original donor, even
   if several different donors have identical images at the current cut. *)
Definition ds_directions_def:
  ds_directions nodes turn paths w = MAP (λv. (v,ds_result turn paths w v)) nodes
End

Definition ds_plan_def:
  ds_plan nodes edges lift offers pin turn root paths =
    case ds_roots nodes edges lift offers pin turn root paths of
      [] => NONE
    | w::rest => OPTION_MAP (λds. (w,ds))
           (ds_fill lift offers (ds_directions nodes turn paths w))
End

Triviality ds_filled_root:
  MEM w (ds_roots nodes edges lift offers pin turn root paths) ==>
  ds_ok nodes edges lift offers pin turn (ds_result turn paths w) /\
  IS_SOME (ds_fill lift offers (ds_directions nodes turn paths w))
Proof
  simp[ds_roots_def,MEM_FILTER] >> strip_tac >>
  `ds_ok nodes edges lift offers pin turn (ds_result turn paths w)`
     by metis_tac[ds_rebuilt] >>
  fs[ds_fill_exists,ds_directions_def,ds_ok_def,ds_local_def,EVERY_MEM,MEM_MAP,FORALL_PROD] >>
  metis_tac[]
QED

Theorem ds_plan_sound:
  ds_plan nodes edges lift offers pin turn root paths = SOME (w,ds) ==>
  ds_ok nodes edges lift offers pin turn (ds_result turn paths w) /\
  LIST_REL (ds_realizes lift offers) (ds_directions nodes turn paths w) ds
Proof
  Cases_on `ds_roots nodes edges lift offers pin turn root paths` >> simp[ds_plan_def] >>
  strip_tac >> gvs[] >>
  `MEM h (ds_roots nodes edges lift offers pin turn root paths)` by simp[] >>
  metis_tac[ds_filled_root,ds_fill_sound]
QED

Theorem ds_plan_exists:
  ds_spans nodes edges root paths ==>
  (IS_SOME (ds_plan nodes edges lift offers pin turn root paths) <=>
   ?f. ds_ok nodes edges lift offers pin turn f)
Proof
  strip_tac >>
  Cases_on `ds_roots nodes edges lift offers pin turn root paths` >> simp[ds_plan_def]
  >- (CCONTR_TAC >> fs[] >>
      `MEM (f root) (ds_roots nodes edges lift offers pin turn root paths)`
       by metis_tac[ds_solutions] >> rfs[]) >>
  `MEM h (ds_roots nodes edges lift offers pin turn root paths)` by simp[] >>
  drule ds_filled_root >> Cases_on `ds_fill lift offers (ds_directions nodes turn paths h)` >>
  simp[] >> metis_tac[]
QED


(* Composing two registered itineraries keeps all their labels on the tape.
   Its action on a witness is the partial Kleisli composite. *)
Theorem ds_follow_append:
  !p w. ds_follow turn (p ++ q) w =
    case ds_follow turn p w of NONE => NONE | SOME u => ds_follow turn q u
Proof
  Induct >> simp[ds_follow_def] >> gen_tac >> PairCases_on `h` >>
  gen_tac >> Cases_on `turn h0 h1 h2 w` >> simp[ds_follow_def]
QED

Theorem ds_route_append:
  !p s. ds_route edges s (p ++ q) =
    case ds_route edges s p of NONE => NONE | SOME t => ds_route edges t q
Proof
  Induct >> simp[ds_route_def] >> gen_tac >> PairCases_on `h` >>
  gen_tac >> simp[ds_route_def] >> rw[]
QED

Theorem ds_agree_directions:
  ds_spans nodes edges root paths /\ ds_spans nodes edges root other /\
  MEM w (ds_roots nodes edges lift offers pin turn root paths) ==>
  ds_directions nodes turn paths w = ds_directions nodes turn other w
Proof
  strip_tac >>
  `?f. ds_ok nodes edges lift offers pin turn f /\ f root = w`
    by metis_tac[ds_solutions] >>
  `!v. MEM v nodes ==>
       ds_follow turn (paths v) w = SOME (f v) /\
       ds_follow turn (other v) w = SOME (f v)` by metis_tac[ds_forced] >>
  simp[ds_directions_def,MAP_EQ_f,ds_result_def] >> metis_tac[]
QED

(* The recorded routes may differ. With the same registrations and root
   their validated executions recover precisely the same source donors. *)
Theorem ds_plan_route_independent:
  ds_spans nodes edges root paths /\ ds_spans nodes edges root other ==>
  ds_plan nodes edges lift offers pin turn root paths =
  ds_plan nodes edges lift offers pin turn root other
Proof
  strip_tac >>
  `ds_roots nodes edges lift offers pin turn root paths =
   ds_roots nodes edges lift offers pin turn root other` by metis_tac[ds_route_independent] >>
  qpat_x_assum `ds_roots _ _ _ _ _ _ _ paths = _`
    (fn th => pure_rewrite_tac[ds_plan_def,th] >> assume_tac th) >>
  Cases_on `ds_roots nodes edges lift offers pin turn root other` >> simp[] >>
  `MEM h (ds_roots nodes edges lift offers pin turn root paths)`
    by rfs[] >>
  `ds_directions nodes turn paths h = ds_directions nodes turn other h`
    by metis_tac[ds_agree_directions] >>
  simp[]
QED

(* Tables represent only declared slots. Enumerate one local witness per
   distinct slot, so a repeated address never branches independently. *)
Definition ds_tables_def:
  ds_tables pool [] = [[]] /\
  ds_tables pool (v::vs) =
    FLAT (MAP (\w. MAP (CONS (v,w)) (ds_tables pool vs)) (nub (pool v)))
End

Definition ds_table_def:
  ds_table f nodes = MAP (\v. (v,f v)) nodes
End

Definition ds_read_def:
  ds_read rows v = THE (ALOOKUP rows v)
End

Triviality ds_table_possible:
  !nodes. MEM (ds_table f nodes) (ds_tables pool nodes) <=>
          EVERY (\v. MEM (f v) (pool v)) nodes
Proof
  Induct >> fs[ds_tables_def,ds_table_def,ds_product_mem,MEM_nub]
QED

Theorem ds_table_reads:
  !nodes v. MEM v nodes ==> ds_read (ds_table f nodes) v = f v
Proof
  Induct >> simp[ds_table_def,ds_read_def,ALOOKUP_def] >> rpt gen_tac >>
  Cases_on `h = v` >> fs[ds_read_def,ds_table_def]
QED

(* The membership and pin checks run before the product grows. Internal
   edge checks may involve an arbitrary partial transport and a cycle. The
   closure below is called only on the slots it contains. *)
Definition ds_backtrack_def:
  ds_backtrack nodes edges lift offers pin turn =
    MAP (\rows. ds_table (ds_read rows) nodes)
      (FILTER (\rows. ds_ok nodes edges lift offers pin turn (ds_read rows))
        (ds_tables (\v. FILTER (ds_local lift offers pin v) (ds_pool lift offers v))
                   (nub nodes)))
End

Theorem ds_backtrack_exact:
  ds_internal nodes edges ==>
  (MEM rows (ds_backtrack nodes edges lift offers pin turn) <=>
   ?f. ds_ok nodes edges lift offers pin turn f /\ rows = ds_table f nodes)
Proof
  strip_tac >> simp[ds_backtrack_def,MEM_MAP,MEM_FILTER] >> eq_tac
  >- (strip_tac >> metis_tac[]) >>
  disch_then (qx_choose_then `f` strip_assume_tac) >>
  qexists_tac `ds_table f (nub nodes)` >>
  `!v. MEM v nodes ==> ds_read (ds_table f (nub nodes)) v = f v`
    by metis_tac[ds_table_reads,MEM_nub] >>
  `ds_ok nodes edges lift offers pin turn (ds_read (ds_table f (nub nodes)))`
    by metis_tac[ds_agree_on_slots] >>
  simp[ds_table_possible,EVERY_MEM,MEM_FILTER,MEM_nub] >>
  conj_tac
  >- (gvs[ds_table_def] >> irule MAP_CONG >> simp[]) >>
  fs[ds_ok_def,EVERY_MEM,ds_local_def]
QED

(* In particular the exhaustive table can decide unanchored, disconnected
   and cyclic systems, including the empty system. *)
Theorem ds_backtrack_exists:
  ds_internal nodes edges ==>
  (ds_backtrack nodes edges lift offers pin turn <> [] <=>
   ?f. ds_ok nodes edges lift offers pin turn f)
Proof
  strip_tac >>
  `!rows. MEM rows (ds_backtrack nodes edges lift offers pin turn) <=>
     ?f. ds_ok nodes edges lift offers pin turn f /\ rows = ds_table f nodes`
     by (gen_tac >> irule ds_backtrack_exact >> simp[]) >>
  Cases_on `ds_backtrack nodes edges lift offers pin turn` >> simp[]
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!rows. _ <=> _` (qspec_then `ds_table f nodes` mp_tac) >>
      simp[] >> qexists_tac `f` >> simp[]) >>
  qpat_x_assum `!rows. _ <=> _` (qspec_then `h` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* A routed chart can use one finite anchor pool in place of the product
   over every local scope, with exactly the same possible repair tables. *)
Theorem ds_backtrack_routed:
  ds_spans nodes edges root paths ==>
  (MEM rows (ds_backtrack nodes edges lift offers pin turn) <=>
   ?w. MEM w (ds_roots nodes edges lift offers pin turn root paths) /\
       rows = ds_directions nodes turn paths w)
Proof
  strip_tac >>
  `ds_internal nodes edges` by fs[ds_internal_def,ds_spans_def] >>
  simp[ds_backtrack_exact] >> eq_tac
  >- (disch_then (qx_choose_then `f` strip_assume_tac) >>
      qexists_tac `f root` >> conj_tac >- metis_tac[ds_solutions] >>
      `!v. MEM v nodes ==> ds_follow turn (paths v) (f root) = SOME (f v)`
        by metis_tac[ds_forced] >>
      simp[ds_directions_def,ds_table_def,ds_result_def,MAP_EQ_f]) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qexists_tac `ds_result turn paths w` >>
  simp[ds_directions_def,ds_table_def] >>
  metis_tac[ds_filled_root]
QED

Theorem sx_pool_id:
  ds_pool (λv a. SOME a) offers v = offers v
Proof
  rw[ds_pool_def] >> qspec_tac (`offers v`,`xs`) >> Induct >> simp[ds_decode_def]
QED

Definition sx_flip_def:
  sx_flip s b t (v,h) = SOME (v,h <> b)
End
Definition sx_offers_def:
  sx_offers v i = [(v,F);(v,T)]
End

Definition sx_chain_def:
  sx_chain s [] = [] /\
  sx_chain s (b::bs) = (s,b,SUC s)::sx_chain (SUC s) bs
End
Definition sx_parity_def:
  sx_parity [] = F /\
  sx_parity (b::bs) = (b <> sx_parity bs)
End
Definition sx_trace_def:
  sx_trace h bs 0 = h /\
  sx_trace h [] (SUC i) = h /\
  sx_trace h (b::bs) (SUC i) = sx_trace (h <> b) bs i
End

Triviality sx_flip_read:
  sx_flip s b t w = SOME (FST w,SND w <> b)
Proof
  Cases_on `w` >> simp[sx_flip_def]
QED

Triviality sx_tip:
  !bs h. sx_trace h bs (LENGTH bs) = (h <> sx_parity bs)
Proof
  Induct >> simp[sx_trace_def,sx_parity_def] >> metis_tac[]
QED

Triviality sx_path_forced:
  !bs s f. EVERY (λ(i,b,j). sx_flip i b j (f i) = SOME (f j)) (sx_chain s bs) ==>
    SND (f (s + LENGTH bs)) = (SND (f s) <> sx_parity bs)
Proof
  Induct >> simp[sx_chain_def,sx_parity_def] >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`SUC s`,`f`] mp_tac) >>
  asm_simp_tac (srw_ss()) [ADD_CLAUSES] >>
  Cases_on `f s` >> Cases_on `f (SUC s)` >> fs[sx_flip_read] >> metis_tac[]
QED

Triviality sx_path_construct:
  !bs s f h. (!i. i <= LENGTH bs ==> f (s+i) = (v,sx_trace h bs i)) ==>
   EVERY (λ(i,b,j). sx_flip i b j (f i) = SOME (f j)) (sx_chain s bs)
Proof
  Induct >> simp[sx_chain_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (`f s = (v,h')` by
        (qpat_x_assum `!i. i <= _ ==> _` (qspec_then `0` mp_tac) >>
         simp[sx_trace_def]) >>
      `f (SUC s) = (v,h' <> h)` by
        (qpat_x_assum `!i. i <= _ ==> _` (qspec_then `SUC 0` mp_tac) >>
         simp[sx_trace_def,ADD_CLAUSES]) >>
      simp[sx_flip_read]) >>
  first_x_assum (qspecl_then [`SUC s`,`f`,`h' <> h`] mp_tac) >>
  impl_tac >| [ALL_TAC,simp[]] >>
  rpt strip_tac >> qpat_x_assum `!i. i <= _ ==> _` (qspec_then `SUC i` mp_tac) >>
  simp[sx_trace_def,ADD_CLAUSES]
QED

(* A chip may carry the same reading v through every edge of a closed
   itinerary and return with a different cited witness. The section exists
   exactly when the closing seam cancels the flips accumulated en route. *)
Theorem sx_cycle_classification:
  (?f. ds_ok (GENLIST I (SUC (LENGTH bs)))
         (sx_chain 0 bs ++ [(LENGTH bs,closing,0)]) (λi a. SOME a)
         (sx_offers v) (λi. NONE) sx_flip f) <=>
  closing = sx_parity bs
Proof
  eq_tac >-
    (rw[ds_ok_def,EVERY_APPEND] >>
     drule sx_path_forced >> Cases_on `f 0` >> Cases_on `f (LENGTH bs)` >>
     fs[sx_flip_read] >> metis_tac[]) >>
  strip_tac >> qexists_tac `λi. (v,sx_trace F bs i)` >>
  simp[ds_ok_def,ds_local_def,sx_pool_id,sx_offers_def,EVERY_APPEND,
       sx_flip_read,sx_trace_def,sx_tip] >>
  mp_tac (Q.SPECL [`bs`,`0`,`λi. (v,sx_trace F bs i)`,`F`] sx_path_construct) >>
  simp[sx_flip_read]
QED

Definition sx_star_domain_def:
  sx_star_domain n v i =
    MAP (λk. (v,k)) (FILTER (λk. k <> i) (GENLIST I n))
End

Definition sx_star_edges_def:
  sx_star_edges n = MAP (λk. (0n,(),k)) (GENLIST I n)
End

Triviality sx_star_ok:
  ds_ok (FILTER keep (GENLIST I n))
     (FILTER (λ(s,e,t). keep s /\ keep t) (sx_star_edges n))
     (λi a. SOME a) (sx_star_domain n v) (λi. NONE) (λs e t a. SOME a) f <=>
  (!i. i < n /\ keep i ==> ?k. k < n /\ k <> i /\ f i = (v,k)) /\
  (!i. i < n /\ keep 0 /\ keep i ==> f 0 = f i)
Proof
  simp[ds_ok_def,ds_local_def,sx_pool_id,sx_star_domain_def,sx_star_edges_def,
       EVERY_FILTER,EVERY_MAP,EVERY_MEM,MEM_FILTER,MEM_MAP,MEM_GENLIST,FORALL_PROD] >>
  metis_tac[]
QED

(* Even stationary transports at one contractible star admit obstructions
   of arbitrary finite arity. Deleting any slot frees its own citation for
   all remaining slots, without any observable change in the value. *)
Theorem sx_star_arity:
  0 < n ==>
  ((?f. ds_ok (FILTER keep (GENLIST I n))
     (FILTER (λ(s,e,t). keep s /\ keep t) (sx_star_edges n))
     (λi a. SOME a) (sx_star_domain n v) (λi. NONE) (λs e t a. SOME a) f /\
     !i. FST (f i) = v) <=> ?i. i < n /\ ~keep i)
Proof
  simp[sx_star_ok] >> strip_tac >> eq_tac
  >- (strip_tac >> CCONTR_TAC >> fs[] >>
      `?k. k < n /\ f 0 = (v,k)` by metis_tac[] >>
      `?j. j < n /\ j <> k /\ f k = (v,j)` by metis_tac[] >>
      `f 0 = f k` by metis_tac[] >> gvs[]) >>
  strip_tac >> qexists_tac `λk:num. (v,i)` >> simp[] >> metis_tac[]
QED
