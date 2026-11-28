Theory holeFutureOrder
Ancestors
  holeFutureCertificate holeProtocol residentCalculus holeDonation holeFutureCuts replyProtocolObservation replyProtocolCut replyProtocol
  dependentRepairSupport list rich_list pred_set pair option

(* A demand manifest is the order in which its ungrounded facts are reported.
   A cut hides paid facts; it preserves the relative order of the survivors. *)
Definition hfo_before_def:
  (hfo_before x y [] <=> F) /\
  (hfo_before x y (h::t) <=> (h = x /\ MEM y t) \/ hfo_before x y t)
End

Theorem hfo_before_mem:
  !xs. hfo_before x y xs ==> MEM x xs /\ MEM y xs
Proof Induct >> simp[hfo_before_def] >> metis_tac[]
QED

Theorem hfo_no_reverse:
  !xs x y. ALL_DISTINCT xs /\ hfo_before x y xs ==> ~hfo_before y x xs
Proof Induct >> simp[hfo_before_def] >> metis_tac[hfo_before_mem]
QED

Theorem hfo_order_rigid:
  !xs ys. ALL_DISTINCT xs /\ ALL_DISTINCT ys /\ set xs = set ys /\
    (!x y. ~(hfo_before x y xs /\ hfo_before y x ys)) ==> xs = ys
Proof
  Induct >- (Cases >> simp[]) >>
  rpt gen_tac >> Cases_on `ys` >> simp[] >> strip_tac >>
  `!v. MEM v (h::xs) <=> MEM v (h'::t)` by
    (simp[] >> fs[EXTENSION] >> metis_tac[]) >>
  `h = h'` by
    (CCONTR_TAC >>
     `MEM h t /\ MEM h' xs` by metis_tac[MEM] >>
     metis_tac[hfo_before_def]) >>
  gvs[] >>
  `set xs = set t` by (rw[EXTENSION] >> fs[EXTENSION] >> metis_tac[]) >>
  metis_tac[hfo_before_def]
QED

Theorem hfo_same_order:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys /\ set xs = set ys ==>
  ((xs = ys) <=> ~?x y. hfo_before x y xs /\ hfo_before y x ys)
Proof metis_tac[hfo_order_rigid,hfo_no_reverse]
QED

Theorem hfo_filter:
  !xs. hfo_before x y (FILTER p xs) <=> p x /\ p y /\ hfo_before x y xs
Proof Induct >> simp[hfo_before_def] >> rw[hfo_before_def,MEM_FILTER] >> metis_tac[]
QED

(* Every fact present on just one side must be paid. Every reversed pair
   contributes a disjunction: paying either endpoint removes that inversion. *)
Definition hfo_covers_def:
  hfo_covers xs ys paid <=>
    (!x. (MEM x xs <> MEM x ys) ==> x IN paid) /\
    (!x y. hfo_before x y xs /\ hfo_before y x ys ==> x IN paid \/ y IN paid)
End

Theorem hfo_residual_order:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys ==>
  (FILTER (λx. x NOTIN paid) xs = FILTER (λx. x NOTIN paid) ys <=>
    hfo_covers xs ys paid)
Proof
  strip_tac >>
  `ALL_DISTINCT (FILTER (λx. x NOTIN paid) xs) /\ ALL_DISTINCT (FILTER (λx. x NOTIN paid) ys)`
    by metis_tac[FILTER_ALL_DISTINCT] >>
  `(FILTER (λx. x NOTIN paid) xs = FILTER (λx. x NOTIN paid) ys) <=>
     (set (FILTER (λx. x NOTIN paid) xs) = set (FILTER (λx. x NOTIN paid) ys) /\
      !x y. ~(hfo_before x y (FILTER (λx. x NOTIN paid) xs) /\
               hfo_before y x (FILTER (λx. x NOTIN paid) ys)))`
    by metis_tac[hfo_same_order] >>
  asm_rewrite_tac[] >> simp[EXTENSION,MEM_FILTER,hfo_filter,hfo_covers_def] >> metis_tac[]
QED

(* Characterize permanent coalescence after a donation, uniformly over
   all subsequent cuts obtained by adding further evidence. *)
Theorem hfo_future_exact:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys ==>
  ((!later. rpo_at (later ++ (gift ++ base)) (SOME (left,xs)) =
            rpo_at (later ++ (gift ++ base)) (SOME (right,ys))) <=>
   left = right /\ hfo_covers xs ys (set gift UNION set base))
Proof
  strip_tac >> pure_rewrite_tac[hd_future_exact,hd_residue_def,SOME_11,PAIR_EQ,GSYM LIST_TO_SET_APPEND] >>
  `(FILTER (λx. x NOTIN set (gift ++ base)) xs = FILTER (λx. x NOTIN set (gift ++ base)) ys) <=>
     hfo_covers xs ys (set (gift ++ base))` by (irule hfo_residual_order >> simp[]) >>
  fs[]
QED

Theorem hfo_native_distinct:
  rpo_describe G vs p fields = SOME (e,ds) ==> ALL_DISTINCT ds
Proof
  Cases_on `rp_check_code G p` >> simp[rpo_describe_def] >>
  Cases_on `rp_walk (p,vs) fields` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `rp_peek x0 x1` >> simp[] >> strip_tac >> gvs[]
QED

Theorem hfo_native_screens:
  rpo_describe G vs p fields = SOME (e,xs) /\
  rpo_describe H ws q inputs = SOME (z,ys) ==>
  ((!later.
    rpo_screen (REVERSE fields ++ vs) (rp_inspect G vs p fields (later ++ (gift ++ base))) =
    rpo_screen (REVERSE inputs ++ ws) (rp_inspect H ws q inputs (later ++ (gift ++ base)))) <=>
   e = z /\ hfo_covers xs ys (set gift UNION set base))
Proof
  strip_tac >>
  `ALL_DISTINCT xs /\ ALL_DISTINCT ys` by metis_tac[hfo_native_distinct] >>
  pure_rewrite_tac[GSYM rpo_adequate] >> asm_rewrite_tac[] >> irule hfo_future_exact >> simp[]
QED

(* The base already pays some obligations. A donated fact has a private
   reason if it is the only remaining way to erase a membership mismatch
   or an inversion. The endpoint tests also allow a repeated fact. *)
Definition hfo_private_def:
  hfo_private xs ys base gift x <=>
    x NOTIN base /\
    ((MEM x xs <> MEM x ys) \/
     ?s t. hfo_before s t xs /\ hfo_before t s ys /\
           ((s = x /\ (t = x \/ t NOTIN base UNION gift)) \/
            (t = x /\ (s = x \/ s NOTIN base UNION gift))))
End

Triviality hfo_up:
  drs_up U (λg. hfo_covers xs ys (base UNION g))
Proof simp[drs_up_def,hfo_covers_def,SUBSET_DEF] >> metis_tac[]
QED

Triviality hfo_delete:
  hfo_covers xs ys (base UNION gift) ==>
  (~hfo_covers xs ys (base UNION (gift DELETE x)) <=> hfo_private xs ys base gift x)
Proof simp[hfo_covers_def,hfo_private_def] >> metis_tac[]
QED

Theorem hfo_private_exact:
  drs_min U (λg. hfo_covers xs ys (base UNION g)) gift <=>
    gift SUBSET U /\ hfo_covers xs ys (base UNION gift) /\
    !x. x IN gift ==> hfo_private xs ys base gift x
Proof simp[MATCH_MP drs_min_local hfo_up] >> metis_tac[hfo_delete]
QED

Definition hfo_frontier_def:
  hfo_frontier base xs ys inventory = drs_supports
    (λg. FILTER (λx. ~MEM x (base ++ g)) xs = FILTER (λx. ~MEM x (base ++ g)) ys)
    inventory
End

Theorem hfo_frontier_exact:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys ==>
  (g IN drs_bundles (hfo_frontier base xs ys inventory) <=>
   g SUBSET set inventory /\ hfo_covers xs ys (set base UNION g) /\
     !x. x IN g ==> hfo_private xs ys (set base) g x)
Proof
  strip_tac >> simp[hfo_frontier_def,GSYM hfo_private_exact] >>
  irule drs_supports_exact >> simp[hfo_up,drs_rep_def] >>
  rpt strip_tac >> mp_tac (Q.INST [`paid` |-> `set base UNION set g`] hfo_residual_order) >>
  simp[]
QED

(* The solver enumerates both singleton repairs of a two-fact inversion.
   Repetition in the input inventory does not duplicate either answer. *)
Theorem hfo_two_minima:
  a <> b ==> hfo_frontier [] [a;b] [b;a] [a;b] = [[b];[a]] /\
              ~(set [a] SUBSET set [b]) /\ ~(set [b] SUBSET set [a])
Proof
  strip_tac >> simp[hfo_frontier_def,drs_supports_def,drs_subsets_def,drs_check_def,nub_def,LET_THM]
QED

Definition hfo_forced_def:
  hfo_forced xs ys base =
    {x | x NOTIN base /\ ((MEM x xs <> MEM x ys) \/
                         (hfo_before x x xs /\ hfo_before x x ys))}
End

(* To test whether an individual fact is unavoidable, give every other fact.
   An inversion between distinct facts cannot by itself force either one. *)
Theorem hfo_forced_exact:
  x IN hfo_forced xs ys base <=>
  !gift. hfo_covers xs ys (base UNION gift) ==> x IN gift
Proof
  simp[hfo_forced_def] >> eq_tac
  >- (simp[hfo_covers_def] >> metis_tac[]) >>
  strip_tac >> first_x_assum (qspec_then `UNIV DELETE x` mp_tac) >>
  simp[hfo_covers_def] >> metis_tac[]
QED

Theorem hfo_least_iff:
  (hfo_covers xs ys (base UNION gift) /\
    !g. hfo_covers xs ys (base UNION g) ==> gift SUBSET g) <=>
  gift = hfo_forced xs ys base /\
    hfo_covers xs ys (base UNION (hfo_forced xs ys base))
Proof
  eq_tac >> strip_tac >-
    (`gift = hfo_forced xs ys base` by
       (rw[EXTENSION,hfo_forced_exact] >> fs[SUBSET_DEF] >> metis_tac[]) >>
     fs[]) >>
  gvs[] >> simp[SUBSET_DEF,hfo_forced_exact]
QED

(* On a genuine ordered manifest, every inversion has two common endpoints.
   A least donation exists precisely when the base already hits every such
   inversion; the remaining forced donation is the membership difference. *)
Theorem hfo_order_least:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys ==>
  ((?gift. hfo_covers xs ys (base UNION gift) /\
      !g. hfo_covers xs ys (base UNION g) ==> gift SUBSET g) <=>
   !x y. hfo_before x y xs /\ hfo_before y x ys ==> x IN base \/ y IN base)
Proof
  strip_tac >> `!x. ~hfo_before x x xs /\ ~hfo_before x x ys` by metis_tac[hfo_no_reverse] >>
  simp[hfo_least_iff,hfo_covers_def,hfo_forced_def] >>
  metis_tac[hfo_before_mem]
QED


Triviality hfo_trim:
  hfo_covers xs ys (base UNION (gift INTER (set xs UNION set ys))) <=>
  hfo_covers xs ys (base UNION gift)
Proof simp[hfo_covers_def] >> metis_tac[hfo_before_mem]
QED

(* Actual donations are finite lists. Restricting a set-valued candidate
   to these two manifests preserves its effect and makes it finite. *)
Theorem hfo_finite_least:
  ALL_DISTINCT xs /\ ALL_DISTINCT ys ==>
  ((?gift. FINITE gift /\ hfo_covers xs ys (base UNION gift) /\
           !g. FINITE g /\ hfo_covers xs ys (base UNION g) ==> gift SUBSET g) <=>
   !x y. hfo_before x y xs /\ hfo_before y x ys ==> x IN base \/ y IN base)
Proof
  strip_tac >>
  `!g. FINITE (g INTER (set xs UNION set ys))` by (gen_tac >> irule FINITE_INTER >> simp[]) >>
  `(?gift. hfo_covers xs ys (base UNION gift) /\
       !g. hfo_covers xs ys (base UNION g) ==> gift SUBSET g) <=>
   !x y. hfo_before x y xs /\ hfo_before y x ys ==> x IN base \/ y IN base`
    by (irule hfo_order_least >> simp[]) >>
  pop_assum (fn th => pure_rewrite_tac[GSYM th]) >> eq_tac
  >- (disch_then (qx_choose_then `g` strip_assume_tac) >> qexists_tac `g` >> simp[] >>
      rpt strip_tac >> metis_tac[hfo_trim,INTER_SUBSET,SUBSET_TRANS]) >>
  disch_then (qx_choose_then `g` strip_assume_tac) >>
  qexists_tac `g INTER (set xs UNION set ys)` >> simp[hfo_trim] >>
  metis_tac[INTER_SUBSET,SUBSET_TRANS]
QED

Theorem hfo_equal_event_now:
  rpo_at cut (SOME (e,xs)) = rpo_at cut (SOME (e,ys)) <=>
    !later. rpo_at (later ++ cut) (SOME (e,xs)) = rpo_at (later ++ cut) (SOME (e,ys))
Proof
  pure_rewrite_tac[hd_future_exact,rpo_at_def,hd_residue_def] >>
  Cases_on `FILTER (λx. ~MEM x cut) xs` >>
  Cases_on `FILTER (λx. ~MEM x cut) ys` >> simp[LET_THM]
QED

Definition hfo_permute_def:
  hfo_permute =
    let A = RGround (RLit 0) (RLit 0); B = RGround (RLit 0) (RLit 1);
        p = RPReturn RNat (RLit 7)
    in RPRead RNat (RPIf (RVar 0) (RLit 0)
        (RPRead A (RPRead B p)) (RPRead B (RPRead A p)))
End

Definition hfo_permute_slots_def:
  hfo_permute_slots = [RVar 0; RLit 3; RLit 3]
End

Theorem hfo_permute_enter:
  hfc_enter 1 [] [] hfo_permute hfo_permute_slots []
Proof EVAL_TAC
QED

Theorem hfo_permute_views:
  hfc_view [] [] hfo_permute hfo_permute_slots [0] =
    SOME (RPOResult NONE 7,[(0,0,3);(0,1,3)]) /\
  hfc_view [] [] hfo_permute hfo_permute_slots [1] =
    SOME (RPOResult NONE 7,[(0,1,3);(0,0,3)])
Proof EVAL_TAC
QED

Theorem hfo_permute_screens:
  let view = hfc_screen [] [] hfo_permute hfo_permute_slots;
      a = (0,0,3); b = (0,1,3)
  in view [0] [] = RPONeeds [a;b] /\ view [1] [] = RPONeeds [b;a] /\
     view [0] [a] = RPONeeds [b] /\ view [1] [a] = RPONeeds [b] /\
     view [0] [b] = RPONeeds [a] /\ view [1] [b] = RPONeeds [a] /\
     view [0] [a;b] = RPOOpen (RPOResult NONE 7) /\
     view [1] [a;b] = RPOOpen (RPOResult NONE 7)
Proof simp[LET_THM,hfc_actual_screen,hfo_permute_views] >> EVAL_TAC
QED
