Theory presentedClockDecision
Ancestors
  presentedClockObservation list rich_list option relation pair arithmetic alist

(* Eliminate the finite list of possible intermediate vertices. Labels remain
   in traversal order, so a successful search can be checked independently. *)
Definition pcd_path_def:
  pcd_path [] get x y =
    (if x = y then SOME [] else OPTION_MAP (λw. [w]) (get x y)) /\
  pcd_path (v::vs) get x y =
    (case pcd_path vs get x y of SOME labels => SOME labels | NONE =>
     OPTION_BIND (pcd_path vs get x v)
       (λleft. OPTION_MAP (APPEND left) (pcd_path vs get v y)))
End

Definition pcd_follow_def:
  pcd_follow step x [] = SOME x /\
  pcd_follow step x (l::ls) =
    OPTION_BIND (step x l) (λz. pcd_follow step z ls)
End

Theorem pcd_follow_append:
  !ls x. pcd_follow step x (ls ++ rs) =
    OPTION_BIND (pcd_follow step x ls) (λz. pcd_follow step z rs)
Proof
  Induct >> simp[pcd_follow_def] >> rpt gen_tac >>
  Cases_on `step x h` >> simp[]
QED

Theorem pcd_path_sound:
  (!x y l. get x y = SOME l ==> step x l = SOME y) ==>
  !vs x y ls. pcd_path vs get x y = SOME ls ==> pcd_follow step x ls = SOME y
Proof
  strip_tac >> Induct
  >- (rw[pcd_path_def] >> gvs[pcd_follow_def,OPTION_MAP_EQ_SOME] >>
      metis_tac[]) >>
  rpt gen_tac >> simp[pcd_path_def] >>
  Cases_on `pcd_path vs get x y` >>
  simp[OPTION_BIND_SOME,OPTION_MAP_EQ_SOME,PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >> simp[pcd_follow_append] >>
  metis_tac[]
QED

(* Boolean shadow of the same elimination. Composition is available at
   exactly the listed pivots, with duplicate vertices permitted. *)
Definition pcd_through_def:
  (pcd_through [] R x y <=> x = y \/ R x y) /\
  (pcd_through (v::vs) R x y <=>
    pcd_through vs R x y \/ (pcd_through vs R x v /\ pcd_through vs R v y))
End

Theorem pcd_path_through:
  !vs x y. IS_SOME (pcd_path vs get x y) <=>
    pcd_through vs (λa b. IS_SOME (get a b)) x y
Proof
  Induct >> rpt gen_tac
  >- (simp[pcd_path_def,pcd_through_def] >> rw[] >> Cases_on `get x y` >> simp[]) >>
  simp[pcd_path_def,pcd_through_def] >>
  Cases_on `pcd_path vs get x y` >> Cases_on `pcd_path vs get x h` >>
  Cases_on `pcd_path vs get h y` >> fs[] >> metis_tac[IS_SOME_DEF]
QED

Theorem pcd_through_base:
  !vs x y. x = y \/ R x y ==> pcd_through vs R x y
Proof Induct >> simp[pcd_through_def] >> metis_tac[]
QED

Theorem pcd_through_trans:
  !vs x z y. MEM z vs /\ pcd_through vs R x z /\ pcd_through vs R z y ==>
    pcd_through vs R x y
Proof
  Induct >> simp[pcd_through_def] >> rpt gen_tac >>
  Cases_on `z = h` >> gvs[] >> metis_tac[]
QED

Theorem pcd_path_complete:
  (!x y. R x y ==> MEM y vs /\ IS_SOME (get x y)) ==>
  !x y. RTC R x y ==> IS_SOME (pcd_path vs get x y)
Proof
  strip_tac >> simp[pcd_path_through] >> ho_match_mp_tac RTC_INDUCT >>
  conj_tac >- simp[pcd_through_base] >> rpt strip_tac >>
  irule pcd_through_trans >> qexists_tac `x'` >>
  qpat_x_assum `!a b. R a b ==> _` (qspecl_then [`x`,`x'`] mp_tac) >>
  simp[] >> strip_tac >> irule pcd_through_base >> simp[]
QED

(* A bank of rows shares each pair result across all paths in the next
   elimination layer. Returning this bank also permits many queries over
   one roster. Its entries include certified paths, including the empty path. *)
Definition pcd_tabulate_def:
  pcd_tabulate nodes f =
    MAP (λx. (x,MAP (λy. (y,f x y)) nodes)) nodes
End

Definition pcd_lookup_def:
  pcd_lookup table x y =
    OPTION_BIND (ALOOKUP table x) (λrow. OPTION_JOIN (ALOOKUP row y))
End

Triviality pcd_lookup_map:
  !xs x. MEM x xs ==> ALOOKUP (MAP (λy. (y,f y)) xs) x = SOME (f x)
Proof Induct >> simp[] >> rw[] >> fs[] >> metis_tac[]
QED

Theorem pcd_lookup_tabulate:
  MEM x nodes /\ MEM y nodes ==>
  pcd_lookup (pcd_tabulate nodes f) x y = f x y
Proof simp[pcd_lookup_def,pcd_tabulate_def,pcd_lookup_map]
QED

Definition pcd_table_def:
  pcd_table nodes [] get = pcd_tabulate nodes (pcd_path [] get) /\
  pcd_table nodes (h::vs) get =
    let old = pcd_table nodes vs get in
    pcd_tabulate nodes (λx y. case pcd_lookup old x y of SOME labels => SOME labels | NONE =>
       OPTION_BIND (pcd_lookup old x h)
         (λleft. OPTION_MAP (APPEND left) (pcd_lookup old h y)))
End

Theorem pcd_table_correct:
  !vs x y. EVERY (λv. MEM v nodes) vs /\ MEM x nodes /\ MEM y nodes ==>
    pcd_lookup (pcd_table nodes vs get) x y = pcd_path vs get x y
Proof
  Induct >> simp[pcd_table_def,LET_THM] >>
  rpt strip_tac >> simp[pcd_lookup_tabulate,pcd_path_def]
QED

Triviality pcd_path_keeps_direct:
  !vs. pcd_path [] get x y = SOME labels ==> pcd_path vs get x y = SOME labels
Proof Induct >> simp[] >> rpt strip_tac >> simp[pcd_path_def]
QED

(* The wrapper answers identity and direct edges before allocating a table.
   The table also covers queries whose endpoints are absent from the pivot list. *)
Definition pcd_cached_def:
  pcd_cached vs get x y =
    case pcd_path [] get x y of SOME labels => SOME labels | NONE =>
      let nodes = nub (x::y::vs) in pcd_lookup (pcd_table nodes vs get) x y
End

Theorem pcd_cached_exact:
  pcd_cached vs get x y = pcd_path vs get x y
Proof
  Cases_on `pcd_path [] get x y` >> simp[pcd_cached_def,LET_THM]
  >- (irule pcd_table_correct >> simp[MEM_nub,EVERY_MEM]) >>
  metis_tac[pcd_path_keeps_direct]
QED

(* Endpoint lookups and every recursive pivot stay inside this roster. *)
Theorem pcd_path_local:
  (!a b. MEM a nodes /\ MEM b nodes ==> get a b = alt a b) ==>
  !vs x y. EVERY (λz. MEM z nodes) vs /\ MEM x nodes /\ MEM y nodes ==>
    pcd_path vs get x y = pcd_path vs alt x y
Proof
  strip_tac >> Induct >> simp[pcd_path_def] >> rpt strip_tac >> simp[]
QED


(* Finite proof search for contextual rewrites. A signed suffix is a path on
   ordered pairs of occurrences: both endpoints must read the same letters. *)
Definition pcd_first_def:
  pcd_first f [] = NONE /\
  pcd_first f (h::t) = case f h of NONE => pcd_first f t | SOME w => SOME w
End
Theorem pcd_first_finds:
  !xs. IS_SOME (pcd_first f xs) <=> ?x. MEM x xs /\ IS_SOME (f x)
Proof Induct >> simp[pcd_first_def] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[IS_SOME_DEF]
QED
Theorem pcd_first_sound:
  !xs. pcd_first f xs = SOME y ==> ?x. MEM x xs /\ f x = SOME y
Proof Induct >> simp[pcd_first_def] >> gen_tac >> Cases_on `f h` >> simp[] >> metis_tac[IS_SOME_DEF]
QED
Definition pcd_letters_def:
  pcd_letters ns = FLAT (MAP (λg:num. [(T,g);(F,g)]) ns)
End
Theorem pcd_letters_member[simp]:
  MEM s (pcd_letters ns) <=> MEM (SND s) ns
Proof Cases_on `s` >> Cases_on `q` >> simp[pcd_letters_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED
Definition pcd_pairs_def:
  pcd_pairs ps = FLAT (MAP (λx. MAP (λy. (x,y)) ps) ps)
End
Theorem pcd_pairs_member[simp]:
  MEM (x,y) (pcd_pairs ps) <=> MEM x ps /\ MEM y ps
Proof simp[pcd_pairs_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED
Definition pcd_pair_step_def:
  pcd_pair_step ns f g (x,y) l =
    if MEM (SND l) ns then SOME (pco_letter f g l x,pco_letter f g l y) else NONE
End
Definition pcd_pair_edge_def:
  pcd_pair_edge ns f g ab cd =
    pcd_first (λl. if pcd_pair_step ns f g ab l = SOME cd then SOME l else NONE) (pcd_letters ns)
End
Theorem pcd_pair_edge_sound:
  pcd_pair_edge ns f g ab cd = SOME l ==> pcd_pair_step ns f g ab l = SOME cd
Proof simp[pcd_pair_edge_def] >> strip_tac >> drule pcd_first_sound >> rw[] >> gvs[AllCaseEqs()]
QED
Theorem pcd_pair_edge_complete:
  pcd_pair_step ns f g ab l = SOME cd ==> IS_SOME (pcd_pair_edge ns f g ab cd)
Proof Cases_on `ab` >> simp[pcd_pair_step_def,pcd_pair_edge_def,pcd_first_finds] >>
  rw[] >> qexists_tac `l` >> simp[]
QED
Theorem pcd_follow_word:
  !w x y. pcd_follow (pcd_pair_step ns f g) (x,y) w =
    if pco_legal ns w then SOME (pco_word f g w x,pco_word f g w y) else NONE
Proof Induct >> simp[pcd_follow_def,pco_legal_def,pco_word_def,pcd_pair_step_def] >>
  rpt gen_tac >> Cases_on `MEM (SND h) ns` >> simp[pco_legal_def]
QED
Definition pcd_graph_def:
  pcd_graph ps ns f g a b <=>
    MEM b (pcd_pairs ps) /\ ?l. pcd_pair_step ns f g a l = SOME b
End
Triviality pcd_path_of_word:
  pco_wf ps ns f g rs ==> !w x y.
    MEM x ps /\ MEM y ps /\ pco_legal ns w ==>
    RTC (pcd_graph ps ns f g) (x,y) (pco_word f g w x,pco_word f g w y)
Proof
  strip_tac >> Induct >> simp[pco_word_def,pco_legal_def] >> rpt strip_tac >>
  `MEM (pco_letter f g h x) ps /\ MEM (pco_letter f g h y) ps`
    by metis_tac[pco_letter_member] >>
  `pcd_graph ps ns f g (x,y) (pco_letter f g h x,pco_letter f g h y)`
    by (simp[pcd_graph_def,pcd_pair_step_def] >> metis_tac[]) >>
  metis_tac[RTC_RULES,pco_legal_def]
QED
Definition pcd_suffix_def:
  pcd_suffix ps ns f g a b = pcd_cached (pcd_pairs ps) (pcd_pair_edge ns f g) a b
End
Theorem pcd_suffix_sound:
  pcd_suffix ps ns f g (x,y) (u,v) = SOME w ==>
  pco_legal ns w /\ pco_word f g w x = u /\ pco_word f g w y = v
Proof
  simp[pcd_suffix_def,pcd_cached_exact] >> strip_tac >>
  `pcd_follow (pcd_pair_step ns f g) (x,y) w = SOME (u,v)` by metis_tac[pcd_path_sound,pcd_pair_edge_sound] >>
  fs[pcd_follow_word,AllCaseEqs()]
QED
Theorem pcd_suffix_complete:
  pco_wf ps ns f g rs /\ MEM x ps /\ MEM y ps /\ pco_legal ns w ==>
  IS_SOME (pcd_suffix ps ns f g (x,y) (pco_word f g w x,pco_word f g w y))
Proof
  strip_tac >>
  `RTC (pcd_graph ps ns f g) (x,y) (pco_word f g w x,pco_word f g w y)` by metis_tac[pcd_path_of_word] >>
  simp[pcd_suffix_def,pcd_cached_exact] >>
  irule pcd_path_complete >> qexists_tac `pcd_graph ps ns f g` >>
  simp[pcd_graph_def] >> metis_tac[pcd_pair_edge_complete]
QED

Definition pcd_candidates_def:
  pcd_candidates ps rs = FLAT (MAP (λj. FLAT (MAP (λp. [(j,p,F);(j,p,T)]) ps)) (COUNT_LIST (LENGTH rs)))
End
Triviality pcd_candidates_member:
  MEM (j,p,r) (pcd_candidates ps rs) <=> j < LENGTH rs /\ MEM p ps
Proof Cases_on `r` >> simp[pcd_candidates_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,MEM_COUNT_LIST] >> metis_tac[]
QED

Definition pcd_seed_def:
  pcd_seed f g (u,v) pivot rev =
    let x = pco_word f g u pivot; y = pco_word f g v pivot in if rev then (y,x) else (x,y)
End
Definition pcd_using_def:
  pcd_using search ps ns f g rs x y (j,p,r) =
    if j < LENGTH rs then
      OPTION_BIND (search (pcd_seed f g (EL j rs) p r) (x,y))
        (λw. let c = PCOStep j p w r in
             if pco_endpoints ps ns f g rs c = SOME (x,y) then SOME c else NONE)
    else NONE
End
Definition pcd_propose_def:
  pcd_propose ps ns f g rs = pcd_using (pcd_suffix ps ns f g) ps ns f g rs
End
Definition pcd_cell_def:
  pcd_cell ps ns f g rs x y = pcd_first (pcd_propose ps ns f g rs x y) (pcd_candidates ps rs)
End
Theorem pcd_cell_sound:
  pcd_cell ps ns f g rs x y = SOME c ==> pco_endpoints ps ns f g rs c = SOME (x,y)
Proof
  simp[pcd_cell_def] >> strip_tac >> drule pcd_first_sound >> strip_tac >>
  PairCases_on `x'` >> gvs[pcd_propose_def,pcd_using_def,LET_THM,AllCaseEqs(),OPTION_BIND_SOME]
QED

Definition pcd_both_def:
  pcd_both f g w (a,b) = (pco_word f g w a,pco_word f g w b)
End
Triviality pcd_cell_ends:
  pco_endpoints ps ns f g rs (PCOStep j p w r) = SOME (x,y) <=>
  j < LENGTH rs /\ MEM p ps /\ pco_legal ns w /\
  pco_legal ns (FST (EL j rs)) /\ pco_legal ns (SND (EL j rs)) /\
  pcd_both f g w (pcd_seed f g (EL j rs) p r) = (x,y)
Proof
  Cases_on `EL j rs` >> Cases_on `r` >>
  simp[pco_endpoints_def,pcd_both_def,pcd_seed_def,LET_THM,pco_word_append] >>
  rw[] >> metis_tac[]
QED
Triviality pcd_seed_inside:
  pco_wf ps ns f g rs /\ MEM p ps /\
  pco_legal ns (FST uv) /\ pco_legal ns (SND uv) ==>
  MEM (pcd_seed f g uv p r) (pcd_pairs ps)
Proof
  Cases_on `uv` >> Cases_on `r` >> simp[pcd_seed_def] >> metis_tac[pco_word_member]
QED
Triviality pcd_suffix_witness:
  pco_wf ps ns f g rs /\ MEM seed (pcd_pairs ps) /\ pco_legal ns w /\
  pcd_both f g w seed = (x,y) ==>
  ?s. pcd_suffix ps ns f g seed (x,y) = SOME s /\ pco_legal ns s /\ pcd_both f g s seed = (x,y)
Proof
  Cases_on `seed` >> simp[pcd_both_def] >>
  rpt strip_tac >> gvs[] >>
  metis_tac[pcd_suffix_sound,pcd_suffix_complete,IS_SOME_EXISTS]
QED
Theorem pcd_cell_complete:
  pco_wf ps ns f g rs /\ pco_endpoints ps ns f g rs c = SOME (x,y) ==>
  IS_SOME (pcd_cell ps ns f g rs x y)
Proof
  Cases_on `c` >> rename1 `PCOStep j p w r` >> simp[pcd_cell_ends] >> strip_tac >>
  `MEM (pcd_seed f g (EL j rs) p r) (pcd_pairs ps)` by metis_tac[pcd_seed_inside] >>
  `?s. pcd_suffix ps ns f g (pcd_seed f g (EL j rs) p r) (x,y) = SOME s /\
     pco_legal ns s /\ pcd_both f g s (pcd_seed f g (EL j rs) p r) = (x,y)`
    by metis_tac[pcd_suffix_witness] >>
  simp[pcd_cell_def,pcd_first_finds] >> qexists_tac `(j,p,r)` >>
  simp[pcd_candidates_member,pcd_propose_def,pcd_using_def,pcd_cell_ends,LET_THM]
QED

Definition pcd_rewrite_def:
  pcd_rewrite ps ns f g rs x y <=> ?c. pco_endpoints ps ns f g rs c = SOME (x,y)
End
Triviality pcd_checked_reachable:
  !cs x y. pco_check ps ns f g rs x cs = SOME y ==> RTC (pcd_rewrite ps ns f g rs) x y
Proof Induct >> simp[pco_check_def,pco_cons] >> rpt strip_tac >> gvs[] >>
  metis_tac[pcd_rewrite_def,RTC_RULES]
QED
Triviality pcd_rewrite_inside:
  pco_wf ps ns f g rs /\ pcd_rewrite ps ns f g rs x y ==> MEM y ps
Proof
  simp[pcd_rewrite_def] >> strip_tac >> Cases_on `c` >>
  fs[pco_endpoints_def,LET_THM,AllCaseEqs()] >>
  rpt (qpat_x_assum `(_,_) = (_,_) ` mp_tac) >>
  fs[pco_word_append] >> metis_tac[pco_word_member]
QED
Definition pcd_advance_def:
  pcd_advance ps ns f g rs x c =
    OPTION_BIND (pco_endpoints ps ns f g rs c) (λ(a,b). if x = a then SOME b else NONE)
End
Triviality pcd_cell_advance:
  pcd_cell ps ns f g rs x y = SOME c ==> pcd_advance ps ns f g rs x c = SOME y
Proof simp[pcd_advance_def] >> strip_tac >> drule pcd_cell_sound >> simp[]
QED
Triviality pcd_follow_cells:
  !cs x. pcd_follow (pcd_advance ps ns f g rs) x cs = pco_check ps ns f g rs x cs
Proof
  Induct >> simp[pcd_follow_def,pco_check_def,pcd_advance_def] >> rpt gen_tac >>
  Cases_on `pco_endpoints ps ns f g rs h` >> simp[] >> PairCases_on `x'` >> simp[] >> rw[]
QED

Definition pcd_decide_def:
  pcd_decide ps ns f g rs x y = pcd_cached ps (pcd_cell ps ns f g rs) x y
End
Theorem pcd_decide_sound:
  pcd_decide ps ns f g rs x y = SOME cs ==> pco_check ps ns f g rs x cs = SOME y
Proof
  simp[pcd_decide_def,pcd_cached_exact] >> strip_tac >>
  qspecl_then [`pcd_cell ps ns f g rs`,`pcd_advance ps ns f g rs`] mp_tac
    (Q.GENL [`get`,`step`] pcd_path_sound) >>
  impl_tac >- metis_tac[pcd_cell_advance] >>
  disch_then (qspecl_then [`ps`,`x`,`y`,`cs`] mp_tac) >> simp[pcd_follow_cells]
QED
Theorem pcd_decide_exact:
  pco_wf ps ns f g rs ==>
  (IS_SOME (pcd_decide ps ns f g rs x y) <=> pco_related ps ns f g rs x y)
Proof
  strip_tac >> eq_tac >> strip_tac
  >- metis_tac[IS_SOME_EXISTS,pcd_decide_sound,pco_related_def] >>
  `RTC (pcd_rewrite ps ns f g rs) x y` by metis_tac[pcd_checked_reachable,pco_related_def] >>
  simp[pcd_decide_def,pcd_cached_exact] >> irule pcd_path_complete >> qexists_tac `pcd_rewrite ps ns f g rs` >>
  metis_tac[pcd_cell_complete,pcd_rewrite_def,pcd_rewrite_inside]
QED

(* Prepare the ordered-pair closure once for the whole presentation, then
   prepare the occurrence closure once for all endpoint queries. Lookups can
   share the returned table. Pivot order agrees with the individual search. *)
Definition pcd_suffix_table_def:
  pcd_suffix_table ps ns f g =
    let pivots = pcd_pairs ps in
    pcd_table (nub pivots) pivots (pcd_pair_edge ns f g)
End
Definition pcd_prepare_def:
  pcd_prepare ps ns f g rs =
    let suffixes = pcd_suffix_table ps ns f g;
        candidates = pcd_candidates ps rs
    in pcd_table (nub ps) ps (λx y. pcd_first
       (pcd_using (pcd_lookup suffixes) ps ns f g rs x y) candidates)
End
Definition pcd_answer_def:
  pcd_answer ps table x y = if x = y then SOME [] else
    if MEM x ps /\ MEM y ps then pcd_lookup table x y else NONE
End

Triviality pcd_first_cong:
  !xs. (!x. MEM x xs ==> f x = g x) ==> pcd_first f xs = pcd_first g xs
Proof Induct >> simp[pcd_first_def] >> rpt strip_tac >>
  `f h = g h` by metis_tac[] >> `pcd_first f xs = pcd_first g xs` by metis_tac[] >> simp[]
QED
Triviality pcd_suffix_table_read:
  MEM a (pcd_pairs ps) /\ MEM b (pcd_pairs ps) ==>
  pcd_lookup (pcd_suffix_table ps ns f g) a b = pcd_suffix ps ns f g a b
Proof simp[pcd_suffix_table_def,pcd_suffix_def,LET_THM,pcd_cached_exact] >>
  strip_tac >> irule pcd_table_correct >> simp[MEM_nub,EVERY_MEM]
QED
Triviality pcd_prepared_cell:
  pco_wf ps ns f g rs /\ MEM x ps /\ MEM y ps ==>
  pcd_first (pcd_using (pcd_lookup (pcd_suffix_table ps ns f g)) ps ns f g rs x y)
     (pcd_candidates ps rs) = pcd_cell ps ns f g rs x y
Proof
  strip_tac >> simp[pcd_cell_def,pcd_propose_def] >> irule pcd_first_cong >>
  gen_tac >> PairCases_on `x'` >> simp[pcd_candidates_member] >> strip_tac >>
  `MEM (EL x'0 rs) rs` by metis_tac[MEM_EL] >>
  Cases_on `EL x'0 rs` >> rename1 `EL _ rs = (u,v)` >>
  `pco_legal ns u /\ pco_legal ns v` by (fs[pco_wf_def] >> metis_tac[]) >>
  `MEM (pcd_seed f g (u,v) x'1 x'2) (pcd_pairs ps)` by metis_tac[pcd_seed_inside,FST,SND] >>
  simp[pcd_using_def,pcd_suffix_table_read]
QED

Theorem pcd_prepared_inside:
  pco_wf ps ns f g rs /\ MEM x ps /\ MEM y ps ==>
  pcd_lookup (pcd_prepare ps ns f g rs) x y = pcd_decide ps ns f g rs x y
Proof
  strip_tac >> simp[pcd_prepare_def,LET_THM,pcd_decide_def,pcd_cached_exact] >>
  `EVERY (λz. MEM z (nub ps)) ps /\ MEM x (nub ps) /\ MEM y (nub ps)`
    by simp[EVERY_MEM,MEM_nub] >>
  simp[pcd_table_correct] >> irule pcd_path_local >> qexists_tac `ps` >> simp[EVERY_MEM,pcd_prepared_cell]
QED

Triviality pcd_off_right:
  pco_wf ps ns f g rs ==>
  !x y. RTC (pcd_rewrite ps ns f g rs) x y ==> x = y \/ MEM y ps
Proof strip_tac >> ho_match_mp_tac RTC_INDUCT >> metis_tac[pcd_rewrite_inside]
QED
Triviality pcd_related_inside:
  pco_wf ps ns f g rs /\ pco_related ps ns f g rs x y /\ x <> y ==> MEM x ps /\ MEM y ps
Proof
  strip_tac >>
  `pco_related ps ns f g rs y x` by metis_tac[pco_equivalence] >>
  metis_tac[pcd_off_right,pcd_checked_reachable,pco_related_def]
QED
Theorem pcd_answer_exact:
  pco_wf ps ns f g rs ==>
  pcd_answer ps (pcd_prepare ps ns f g rs) x y = pcd_decide ps ns f g rs x y
Proof
  strip_tac >> Cases_on `x = y`
  >- simp[pcd_answer_def,pcd_decide_def,pcd_cached_def,pcd_path_def] >>
  simp[pcd_answer_def] >> IF_CASES_TAC >> simp[pcd_prepared_inside] >>
  Cases_on `pcd_decide ps ns f g rs x y` >> simp[] >>
  metis_tac[pcd_decide_exact,pcd_related_inside,IS_SOME_DEF]
QED

(* The relation [] = [first] directly exchanges 0 and 1. Exchanging 1 and
   2 with the second clock supplies the common suffix needed for 0 to 2. *)
Theorem pcd_two_clocks:
  let swap = λg x:num. if g = 0 then (if x = 0 then 1 else if x = 1 then 0 else x)
                       else if x = 1 then 2 else if x = 2 then 1 else x;
      rs = [([],[(T,0)])]
  in pcd_decide [0;1;2] [0;1] swap swap rs 0 2 = SOME [PCOStep 0 0 [(T,1)] F] /\
     pco_check [0;1;2] [0;1] swap swap rs 0 [PCOStep 0 0 [(T,1)] F] = SOME 2
Proof EVAL_TAC
QED
