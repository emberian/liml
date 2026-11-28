Theory dependentRepairComposition
Ancestors
  combin frontierPasting list pair alist option arithmetic relation

(* A carried predicate may be observed anywhere in a sequence of edits. A
   seam, or a receiving observation that identifies two witnesses, equates
   their values. Fresh cases can connect previously unrelated old classes
   even when no forward execution carries both old witnesses to one target. *)
Definition drp_law_def:
  drp_law edges f <=> !x y. MEM (x,y) edges ==> f x = f y
End

Definition drp_rename_def:
  drp_rename a b x = if x = a then b else x
End

Definition drp_map_def:
  drp_map h edges = MAP (λ(x,y). (h x,h y)) edges
End

Theorem drp_map_mem:
  MEM (x,y) (drp_map h edges) <=>
  ?u v. MEM (u,v) edges /\ x = h u /\ y = h v
Proof
  simp[drp_map_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

(* Contract the first edge at every remaining incidence and at the queried
   vertex. This visits a triangular number of list cells, without generating
   paths or making an equality decision on functions. *)
Definition drp_rep_def:
  drp_rep [] x = x /\
  drp_rep ((a,b)::es) x =
    drp_rep (drp_map (drp_rename a b) es) (drp_rename a b x)
Termination
  WF_REL_TAC `measure (LENGTH o FST)` >> simp[drp_map_def]
End

Theorem drp_law_cons:
  drp_law ((a,b)::es) f <=> f a = f b /\ drp_law es f
Proof simp[drp_law_def] >> metis_tac[PAIR_EQ]
QED

Theorem drp_rename_sound:
  f a = f b ==> f (drp_rename a b x) = f x
Proof rw[drp_rename_def]
QED

Theorem drp_rename_edges:
  drp_law ((a,b)::es) f ==> drp_law (drp_map (drp_rename a b) es) f
Proof
  simp[drp_law_cons,drp_law_def,drp_map_mem] >> metis_tac[drp_rename_sound]
QED

Theorem drp_rep_sound:
  !es x. drp_law es f ==> f (drp_rep es x) = f x
Proof
  recInduct drp_rep_ind >> simp[drp_rep_def] >>
  metis_tac[drp_rename_edges,drp_rename_sound,drp_law_cons]
QED

Theorem drp_rep_law:
  !es. drp_law es (drp_rep es)
Proof
  gen_tac >> completeInduct_on `LENGTH es` >> rpt strip_tac >> gvs[] >>
  Cases_on `es` >- simp[drp_law_def] >> PairCases_on `h` >> rename1 `(a,b)::rest` >>
  first_x_assum (qspec_then `LENGTH rest` mp_tac) >> simp[] >>
  disch_then (qspec_then `drp_map (drp_rename a b) rest` mp_tac) >>
  simp[drp_map_def] >> rewrite_tac[GSYM drp_map_def] >>
  simp[drp_law_def,drp_rep_def,drp_map_mem] >> rpt strip_tac >>
  gvs[drp_rename_def] >> metis_tac[]
QED

Theorem drp_predicates_separate:
  drp_rep es x = drp_rep es y <=>
  !p:'a -> bool. drp_law es p ==> (p x <=> p y)
Proof
  eq_tac >- metis_tac[drp_rep_sound] >> strip_tac >>
  `drp_law es (λz. drp_rep es x = drp_rep es z)` by
    (simp[drp_law_def] >> metis_tac[drp_rep_law,drp_law_def]) >>
  first_x_assum (qspec_then `λz. drp_rep es x = drp_rep es z` mp_tac) >> simp[]
QED

Theorem drp_map_append:
  drp_map h (xs ++ ys) = drp_map h xs ++ drp_map h ys
Proof simp[drp_map_def]
QED

Theorem drp_map_comp:
  drp_map g (drp_map f es) = drp_map (g o f) es
Proof simp[drp_map_def,MAP_MAP_o,combinTheory.o_DEF,LAMBDA_PROD]
QED

Theorem drp_rep_cons:
  drp_rep ((a,b)::es) = drp_rep (drp_map (drp_rename a b) es) o drp_rename a b
Proof simp[FUN_EQ_THM,drp_rep_def]
QED

(* A compiled prefix of edits can be discarded after pushing its names
   through the incoming obligations of the remaining edits. The address
   of every old or fresh class is exactly the batch result. *)
Triviality drp_empty_map:
  drp_map (drp_rep []) fs = fs
Proof
  Induct_on `fs` >> simp[drp_map_def] >> gen_tac >> PairCases_on `h` >> fs[drp_rep_def,drp_map_def]
QED

Theorem drp_rep_append:
  !es x. !fs. drp_rep (es ++ fs) x =
    drp_rep (drp_map (drp_rep es) fs) (drp_rep es x)
Proof
  recInduct drp_rep_ind >> rpt conj_tac >> rpt gen_tac
  >- simp[drp_empty_map,drp_rep_def] >>
  strip_tac >> gen_tac >>
  simp[drp_rep_def,drp_map_append,drp_rep_cons,GSYM drp_map_comp]
QED

Definition drp_quotient_def:
  drp_quotient es rows = MAP (λ(x,v). (drp_rep es x,v)) rows
End

Definition drp_check_def:
  drp_check es rows = fp_conflict [drp_quotient es rows]
End

Definition drp_holds_def:
  drp_holds es rows f <=> drp_law es f /\ !x v. MEM (x,v) rows ==> f x = v
End

Definition drp_lookup_def:
  drp_lookup es rows x = ALOOKUP (drp_quotient es rows) (drp_rep es x)
End

Definition drp_extend_def:
  drp_extend es rows free x =
    case drp_lookup es rows x of NONE => free (drp_rep es x) | SOME v => v
End

Theorem drp_quotient_mem:
  MEM (k,v) (drp_quotient es rows) <=> ?x. MEM (x,v) rows /\ drp_rep es x = k
Proof simp[drp_quotient_def,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem drp_compatible:
  drp_check es rows = NONE <=>
  !x y v w. MEM (x,v) rows /\ MEM (y,w) rows /\ drp_rep es x = drp_rep es y ==> v = w
Proof
  simp[drp_check_def,fp_finite_none,fp_supports_def,fp_finite_def,drp_quotient_mem] >>
  eq_tac >- metis_tac[SOME_11] >> rw[] >>
  Cases_on `ALOOKUP (drp_quotient es rows) (drp_rep es x)` >>
  gvs[ALOOKUP_NONE,MEM_MAP,EXISTS_PROD,drp_quotient_mem] >>
  imp_res_tac ALOOKUP_MEM >> gvs[drp_quotient_mem] >> metis_tac[]
QED

Theorem drp_lookup_at:
  drp_check es rows = NONE /\ MEM (x,v) rows ==> drp_lookup es rows x = SOME v
Proof
  simp[drp_check_def,fp_finite_none,fp_supports_def,fp_finite_def,drp_lookup_def,
       drp_quotient_mem] >> metis_tac[]
QED

Theorem drp_extend_holds:
  drp_check es rows = NONE ==> drp_holds es rows (drp_extend es rows free)
Proof
  rw[drp_holds_def,drp_law_def]
  >- (`drp_rep es x = drp_rep es y` by metis_tac[drp_rep_law,drp_law_def] >>
      simp[drp_extend_def,drp_lookup_def]) >>
  `drp_lookup es rows x = SOME v` by metis_tac[drp_lookup_at] >> simp[drp_extend_def]
QED

Theorem drp_realize:
  (?f. drp_holds es rows f) <=> drp_check es rows = NONE
Proof
  eq_tac >- (simp[drp_holds_def,drp_compatible] >> metis_tac[drp_rep_sound]) >>
  metis_tac[drp_extend_holds]
QED

Theorem drp_bad_witness:
  drp_check es rows = SOME (k,v,w) ==>
  v <> w /\ ?x y. MEM (x,v) rows /\ MEM (y,w) rows /\ drp_rep es x = k /\ drp_rep es y = k
Proof
  rw[drp_check_def] >> imp_res_tac fp_conflict_witness >>
  gvs[drp_quotient_mem] >> metis_tac[]
QED

Theorem drp_pinned_value:
  drp_lookup es rows x = SOME v /\ drp_holds es rows f ==> f x = v
Proof
  rw[drp_lookup_def,drp_holds_def] >> imp_res_tac ALOOKUP_MEM >>
  gvs[drp_quotient_mem] >> metis_tac[drp_rep_sound]
QED

(* At an unpinned class EVERY Boolean value is realizable independently
   of every other unpinned class. At a pinned class ALL valid sections
   take its witnessed value. This also gives an exact domain of forced
   truth when the future reply fiber acquires new cases. *)
Theorem drp_forced:
  drp_check es rows = NONE ==>
  ((!f. drp_holds es rows f ==> (f x <=> v)) <=> drp_lookup es rows x = SOME v)
Proof
  strip_tac >> eq_tac >> strip_tac >-
    (`drp_holds es rows (drp_extend es rows (K (~v)))` by metis_tac[drp_extend_holds] >>
     qpat_x_assum `!f. _` (qspec_then `drp_extend es rows (K (~v))` mp_tac) >>
     Cases_on `drp_lookup es rows x` >> simp[drp_extend_def] >> Cases_on `v` >> simp[]) >>
  metis_tac[drp_pinned_value]
QED

Definition drp_layer_def:
  drp_layer n es = MAP (λ(x,y). ((n,x),(SUC n,y))) es
End

Definition drp_chain_def:
  drp_chain n [] = [] /\
  drp_chain n (es::more) = drp_layer n es ++ drp_chain (SUC n) more
End

Theorem drp_chain_append:
  !xs n. drp_chain n (xs ++ ys) = drp_chain n xs ++ drp_chain (n+LENGTH xs) ys
Proof Induct >> simp[drp_chain_def,APPEND_ASSOC,ADD_CLAUSES]
QED

Theorem drp_stage_update:
  drp_rep (drp_chain n (xs ++ ys)) x =
  drp_rep (drp_map (drp_rep (drp_chain n xs)) (drp_chain (n+LENGTH xs) ys))
    (drp_rep (drp_chain n xs) x)
Proof metis_tac[drp_rep_append,drp_chain_append]
QED

Definition drp_labels_def:
  drp_labels roots p = MAP (λx. (x,p x)) roots
End

Theorem drp_labels_mem:
  MEM (x,v) (drp_labels roots p) <=> MEM x roots /\ p x = v
Proof simp[drp_labels_def,MEM_MAP] >> metis_tac[]
QED

Theorem drp_labeled_exact:
  drp_check es (drp_labels roots p) = NONE <=>
    !x y. MEM x roots /\ MEM y roots /\ drp_rep es x = drp_rep es y ==> p x = p y
Proof simp[drp_compatible,drp_labels_mem] >> metis_tac[]
QED

Definition drp_enough_def:
  drp_enough small full roots <=> EVERY (λx. EVERY (λy.
    drp_rep full x <> drp_rep full y \/ drp_rep small x = drp_rep small y) roots) roots
End

(* An edit viewer can decide once whether culling parts of the diagram is
   sound for ALL old predicates. When it is unsound, membership of one
   small component constructs a predicate that passes the viewer and
   fails on the actual diagram. *)
Theorem drp_view_complete:
  drp_enough small full roots <=>
    !p:'a -> bool. drp_check small (drp_labels roots p) = NONE ==>
                  drp_check full (drp_labels roots p) = NONE
Proof
  simp[drp_enough_def,EVERY_MEM,drp_labeled_exact] >> eq_tac >- metis_tac[] >>
  strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `λz. drp_rep small x = drp_rep small z` mp_tac) >>
  simp[] >> metis_tac[]
QED

Definition drp_after_def:
  drp_after [] x = [x] /\
  drp_after (es::rest) x = FLAT (MAP (λe. drp_after rest (SND e))
                                          (FILTER (λe. FST e = x) es))
End

Theorem drp_after_step:
  MEM z (drp_after (es::rest) x) <=> ?y. MEM (x,y) es /\ MEM z (drp_after rest y)
Proof simp[drp_after_def,MEM_FLAT,MEM_MAP,MEM_FILTER,EXISTS_PROD] >> metis_tac[]
QED

Definition drp_boundary_def:
  drp_boundary n stages roots = FLAT (MAP (λx.
    MAP (λy. ((n,x),(n+LENGTH stages,y))) (drp_after stages x)) roots)
End

Theorem drp_boundary_mem:
  MEM (u,v) (drp_boundary n stages roots) <=>
    ?x y. MEM x roots /\ MEM y (drp_after stages x) /\ u = (n,x) /\
          v = (n+LENGTH stages,y)
Proof
  simp[drp_boundary_def,MEM_FLAT,MEM_MAP] >> eq_tac >> rpt strip_tac >> gvs[MEM_MAP]
  >> qexists_tac `MAP (λy. ((n,x),(n+LENGTH stages,y))) (drp_after stages x)` >>
  simp[MEM_MAP] >> metis_tac[]
QED

Theorem drp_law_step:
  drp_law (drp_chain n (es::stages)) f <=>
    (!x y. MEM (x,y) es ==> f (n,x) = f (SUC n,y)) /\ drp_law (drp_chain (SUC n) stages) f
Proof
  simp[drp_chain_def,drp_layer_def,drp_law_def,MEM_MAP,EXISTS_PROD] >> metis_tac[PAIR_EQ]
QED

Theorem drp_forward_sound:
  !stages n x y. MEM y (drp_after stages x) /\ drp_law (drp_chain n stages) f ==>
    f (n,x) = f (n+LENGTH stages,y)
Proof
  Induct >- simp[drp_after_def] >>
  simp[drp_after_step,drp_law_step,ADD_CLAUSES] >> metis_tac[ADD_CLAUSES]
QED

Theorem drp_view_necessary:
  drp_law (drp_chain n stages) f ==> drp_law (drp_boundary n stages roots) f
Proof simp[drp_law_def,drp_boundary_mem] >> metis_tac[drp_forward_sound,drp_law_def]
QED

(* Middle case 2 is newly born. It can reach either final observation.
   All forward paths from the two pinned old cases remain separate, yet
   their colors cannot survive simultaneously. *)
Theorem drp_fresh_bridge_obstruction:
  let stages = [[(0n,0n);(1,1)];[(0,0);(1,1);(2,0);(2,1)]];
      old = [((0n,0n),T);((0,1),F)] in
    drp_check (drp_boundary 0 stages [0;1]) old = NONE /\
    drp_check (drp_chain 0 stages) old <> NONE
Proof EVAL_TAC
QED
