Theory conversionSourceTransport
Ancestors
  conversionSource openImage list option pair sum arithmetic combin

(* Changing the representation of cuts preserves the selected phase,
   operation and order of the entire event history. *)
Definition cst_event_def[simp]:
  cst_event f (ph,op,origin,next) = (ph,op,f origin,f next)
End

Definition cst_state_def:
  cst_state f st =
    <| cs_history := MAP f st.cs_history ;
       cs_path := MAP (cst_event f) st.cs_path ;
       cs_fuel := st.cs_fuel |>
End

Definition cst_result_def:
  cst_result f r = (FST r,cst_state f (SND r))
End

Theorem cst_fields[simp]:
  (cst_state f st).cs_history = MAP f st.cs_history /\
  (cst_state f st).cs_path = MAP (cst_event f) st.cs_path /\
  (cst_state f st).cs_fuel = st.cs_fuel
Proof simp[cst_state_def]
QED

Triviality cst_fetch_map:
  !hs n. oi_fetch (MAP f hs) n = OPTION_MAP f (oi_fetch hs n)
Proof Induct >> simp[oi_fetch_def] >> Cases_on `n` >> simp[oi_fetch_def]
QED

Theorem cst_at:
  cs_at ph (MAP f hs) = OPTION_MAP f (cs_at ph hs)
Proof Cases_on `ph` >> simp[cs_at_def,cst_fetch_map]
QED

Triviality cst_at_nil[simp]:
  cs_at ph [] = NONE
Proof Cases_on `ph` >> simp[cs_at_def,oi_fetch_def]
QED

Theorem cst_condition:
  (!s i. read' (f s) i = read s i) ==>
  cs_condition read' ph i v (cst_state f st) = cs_condition read ph i v st
Proof
  strip_tac >> simp[cs_condition_def,cst_at] >>
  Cases_on `cs_at ph st.cs_history` >> simp[]
QED

Theorem cst_step:
  (!live chosen op. act' (f live) (f chosen) op =
                    SUM_MAP I f (act live chosen op)) ==>
  cs_step act' ph op (cst_state f st) = cst_result f (cs_step act ph op st)
Proof
  strip_tac >> simp[cs_step_def,cst_at] >>
  Cases_on `cs_at ph st.cs_history` >> simp[cst_result_def] >>
  Cases_on `st.cs_history` >> gvs[cs_at_def,oi_fetch_def] >>
  Cases_on `st.cs_fuel = 0` >> simp[] >>
  Cases_on `act h x op` >> simp[cst_state_def,cs_state_component_equality]
QED

Triviality cst_bind:
  (!t. g' (cst_state f t) = cst_result f (g t)) ==>
  cs_bind g' (cst_result f r) = cst_result f (cs_bind g r)
Proof Cases_on `r` >> rw[cst_result_def,cs_bind_def]
QED

Triviality cst_branch:
  (!s. y' (cst_state f s) = cst_result f (y s)) /\
  (!s. n' (cst_state f s) = cst_result f (n s)) ==>
  cs_branch test ph y' n' (cst_state f st) = cst_result f (cs_branch test ph y n st)
Proof Cases_on `test` >> simp[cs_branch_def,cst_result_def] >> rw[]
QED

Theorem cst_eval:
  (!s i. read' (f s) i = read s i) /\
  (!live chosen op. act' (f live) (f chosen) op = SUM_MAP I f (act live chosen op)) ==>
  !p st. cs_eval read' act' p (cst_state f st) = cst_result f (cs_eval read act p st)
Proof
  strip_tac >>
  `!ph i v st. cs_condition read' ph i v (cst_state f st) = cs_condition read ph i v st`
    by metis_tac[cst_condition] >> Induct
  >- simp[cs_eval_def,cst_result_def]
  >- simp[cs_eval_def,cst_step]
  >- simp[cs_eval_def,cst_bind]
  >> simp[cs_eval_def,cst_branch]
QED

Triviality cst_second[simp]:
  oi_fetch [a;b] 1 = SOME b
Proof
  EVAL_TAC
QED

(* Two families of resident experiments suffice. A primitive gets one unit of
   fuel and two arbitrary cuts. A zero-fuel conditional distinguishes its arms
   by returning normally or pausing before the primitive is consulted. *)
Definition cst_probe_basis_def:
  cst_probe_basis f read act read' act' <=>
  (!now chosen op.
     let s = <|cs_history := [now;chosen]; cs_path := []; cs_fuel := 1|>;
         p = CSDo (CSPast 0) op in
     cs_eval read' act' p (cst_state f s) = cst_result f (cs_eval read act p s)) /\
  (!s k v.
     let st = <|cs_history := [s]; cs_path := []; cs_fuel := 0|>;
         p = CSIf CSNow k v CSId (CSDo CSNow ARB) in
     cs_eval read' act' p (cst_state f st) = cst_result f (cs_eval read act p st))
End

Theorem cst_basis_primitives:
  cst_probe_basis f read act read' act' ==>
  (!now chosen op. act' (f now) (f chosen) op = SUM_MAP I f (act now chosen op)) /\
  (!s k. read' (f s) k = read s k)
Proof
  rw[cst_probe_basis_def]
  >- (qpat_x_assum `!now chosen op. _` (qspecl_then [`now`,`chosen`,`op`] mp_tac) >>
      Cases_on `act now chosen op` >> Cases_on `act' (f now) (f chosen) op` >>
      simp[cs_eval_def,cs_step_def,cs_at_def,openImageTheory.oi_fetch_def,
           cst_state_def,cst_result_def,cs_state_component_equality])
  >> `!v. (read' (f s) k = SOME v) <=> (read s k = SOME v)` by (
     gen_tac >> qpat_x_assum `!s k v. cs_eval _ _ (CSIf _ _ _ _ _) _ = _`
         (qspecl_then [`s`,`k`,`v`] mp_tac) >>
     simp[cs_eval_def,cs_step_def,cs_at_def,openImageTheory.oi_fetch_def,
          cs_branch_def,cs_condition_def,cst_state_def,cst_result_def] >>
     CASE_TAC >> CASE_TAC >> simp[cst_state_def,cst_result_def]) >>
  Cases_on `read s k` >> Cases_on `read' (f s) k` >> gvs[] >> metis_tac[]
QED

Theorem cst_probe_complete:
  (!p st. cs_eval read' act' p (cst_state f st) =
          cst_result f (cs_eval read act p st)) <=>
  cst_probe_basis f read act read' act'
Proof
  eq_tac
  >- (strip_tac >> simp[cst_probe_basis_def])
  >> metis_tac[cst_basis_primitives,cst_eval]
QED

Theorem cst_eval_iff:
  (!p st. cs_eval read' act' p (cst_state f st) =
          cst_result f (cs_eval read act p st)) <=>
  (!s i. read' (f s) i = read s i) /\
  (!live chosen op. act' (f live) (f chosen) op = SUM_MAP I f (act live chosen op))
Proof
  eq_tac
  >- (REWRITE_TAC[cst_probe_complete] >> strip_tac >> drule cst_basis_primitives >> simp[])
  >> MATCH_ACCEPT_TAC cst_eval
QED

Theorem cst_compile_iff:
  (!p st. cs_exec read' act' (cs_compile p) (cst_state f st) =
          cst_result f (cs_exec read act (cs_compile p) st)) <=>
  (!s i. read' (f s) i = read s i) /\
  (!live chosen op. act' (f live) (f chosen) op = SUM_MAP I f (act live chosen op))
Proof REWRITE_TAC[cs_compile_exact,cst_eval_iff]
QED

Theorem cst_event_id:
  cst_event I = I
Proof simp[FUN_EQ_THM,FORALL_PROD]
QED

Theorem cst_event_comp:
  cst_event g o cst_event f = cst_event (g o f)
Proof simp[FUN_EQ_THM,FORALL_PROD]
QED

Theorem cst_state_id[simp]:
  cst_state I st = st
Proof simp[cs_state_component_equality,cst_event_id]
QED

Theorem cst_state_comp[simp]:
  cst_state g (cst_state f st) = cst_state (g o f) st
Proof simp[cs_state_component_equality,MAP_MAP_o,cst_event_comp]
QED

Theorem cst_result_id[simp]:
  cst_result I r = r
Proof Cases_on `r` >> simp[cst_result_def]
QED

Theorem cst_result_comp[simp]:
  cst_result g (cst_result f r) = cst_result (g o f) r
Proof Cases_on `r` >> simp[cst_result_def]
QED

Theorem cst_eval_comp:
  (!p st. cs_eval read1 act1 p (cst_state f st) =
          cst_result f (cs_eval read0 act0 p st)) /\
  (!p st. cs_eval read2 act2 p (cst_state g st) =
          cst_result g (cs_eval read1 act1 p st)) ==>
  !p st. cs_eval read2 act2 p (cst_state (g o f) st) =
          cst_result (g o f) (cs_eval read0 act0 p st)
Proof
  strip_tac >> rpt gen_tac >> ONCE_REWRITE_TAC[GSYM cst_state_comp] >> simp[]
QED

(* Extend an old reader and action to a sum of archived and new frames.
   A fresh current cut and a fresh *selected* past cut are different
   arguments. A mixed primitive may emit either an old or a new frame. *)
Definition csg_read_def[simp]:
  csg_read old new (INL x) = old x /\
  csg_read old new (INR y) = new y
End

Definition csg_act_def[simp]:
  csg_act old on ofr ff (INL x) (INL y) op = SUM_MAP I INL (old x y op) /\
  csg_act old on ofr ff (INL x) (INR y) op = on x y op /\
  csg_act old on ofr ff (INR x) (INL y) op = ofr x y op /\
  csg_act old on ofr ff (INR x) (INR y) op = ff x y op
End

Theorem csg_same_handlers:
  (csg_read read nr = csg_read read ns /\
   csg_act act ab ba bb = csg_act act xy yx yy) <=>
  (nr = ns /\ ab = xy /\ ba = yx /\ bb = yy)
Proof
  simp[FUN_EQ_THM,FORALL_SUM] >> metis_tac[]
QED

Triviality csg_read_test:
  cs_eval (csg_read old new) act (CSIf CSNow ix v (CSDo CSNow op) CSId)
    (<| cs_history := [INR y]; cs_path := []; cs_fuel := 0 |>) =
  ((if new y ix = SOME v then CSPaused CSNow op else CSOK),
   <| cs_history := [INR y]; cs_path := []; cs_fuel := 0 |>)
Proof
  simp[cs_eval_def,cs_condition_def,cs_at_def,oi_fetch_def,cs_branch_def,cs_step_def] >>
  rw[] >> simp[]
QED

Theorem csg_fresh_read_distinguishes:
  new y ix <> new' y ix ==>
  ?v. cs_eval (csg_read old new) a (CSIf CSNow ix v (CSDo CSNow op) CSId)
           (<| cs_history := [INR y]; cs_path := []; cs_fuel := 0 |>) <>
       cs_eval (csg_read old new') b (CSIf CSNow ix v (CSDo CSNow op) CSId)
           (<| cs_history := [INR y]; cs_path := []; cs_fuel := 0 |>)
Proof
  Cases_on `new y ix` >> Cases_on `new' y ix` >>
  simp[csg_read_test] >> metis_tac[cs_status_distinct]
QED

(* A changed readout or hidden old operation would make some transported
   program observable already on the old shore. New coordinates are free. *)
Theorem csg_embedded_eval:
  cs_eval (csg_read read nr) (csg_act act ab ba bb) p (cst_state INL st) =
  cst_result INL (cs_eval read act p st)
Proof irule cst_eval >> simp[]
QED

Theorem csg_embedded_compile:
  cs_exec (csg_read read nr) (csg_act act ab ba bb) (cs_compile p) (cst_state INL st) =
  cst_result INL (cs_exec read act (cs_compile p) st)
Proof simp[cs_compile_exact,csg_embedded_eval]
QED

Theorem csg_observation_exact:
  ((!p st.
    cs_eval (csg_read read nr) (csg_act act ab ba bb) p st =
    cs_eval (csg_read read ns) (csg_act act xy yx yy) p st) <=>
    (nr = ns /\ ab = xy /\ ba = yx /\ bb = yy))
Proof
  eq_tac >> strip_tac >~ [`nr = ns`] >-
   (`!p st. cs_eval (csg_read read nr) (csg_act act ab ba bb) p (cst_state I st) =
           cst_result I (cs_eval (csg_read read ns) (csg_act act xy yx yy) p st)` by simp[] >>
    drule (iffLR cst_eval_iff) >> simp[FORALL_SUM,FUN_EQ_THM] >> metis_tac[]) >>
  gvs[]
QED

Theorem csg_compiled_observation_exact:
  ((!p st.
    cs_exec (csg_read read nr) (csg_act act ab ba bb) (cs_compile p) st =
    cs_exec (csg_read read ns) (csg_act act xy yx yy) (cs_compile p) st) <=>
    (nr = ns /\ ab = xy /\ ba = yx /\ bb = yy))
Proof REWRITE_TAC[cs_compile_exact,csg_observation_exact]
QED

(* This construction exhausts all machines that are conservative on the old
   frame type. Their behavior on the extra frames can be recovered simply by
   restricting the target handlers to the corresponding summands. *)
Theorem csg_all_extensions:
  (!p st. cs_eval read' act' p (cst_state INL st) =
          cst_result INL (cs_eval read act p st)) <=>
  ?nr ab ba bb. read' = csg_read read nr /\ act' = csg_act act ab ba bb
Proof
  eq_tac
  >- (REWRITE_TAC[cst_eval_iff] >> strip_tac >>
      qexistsl_tac [`λy. read' (INR y)`, `λx y. act' (INL x) (INR y)`,
                    `λy x. act' (INR y) (INL x)`, `λx y. act' (INR x) (INR y)`] >>
      simp[FUN_EQ_THM,FORALL_SUM])
  >> rw[] >> simp[csg_embedded_eval]
QED

(* A saved screenshot may already carry a trace even when execution is
   paused. Check its archived event inputs and outputs as well as the live
   cut stack to recognize states coming wholly from the old machine. *)
Definition csg_old_event_def[simp]:
  csg_old_event (ph,op,origin,next) <=> ISL origin /\ ISL next
End

Definition csg_old_state_def:
  csg_old_state st <=> EVERY ISL st.cs_history /\ EVERY csg_old_event st.cs_path
End

Triviality csg_old_frames:
  !hs. MAP (INL o OUTL) hs = hs <=> EVERY ISL hs
Proof Induct >> simp[] >> Cases >> simp[]
QED

Triviality csg_old_events:
  !es. MAP (cst_event (INL o OUTL)) es = es <=> EVERY csg_old_event es
Proof Induct >> simp[] >> PairCases >> Cases_on `h2` >> Cases_on `h3` >> simp[]
QED

Theorem csg_old_roundtrip:
  cst_state INL (cst_state OUTL st) = st <=> csg_old_state st
Proof simp[cs_state_component_equality,csg_old_state_def,MAP_MAP_o,cst_event_comp,
           csg_old_frames,csg_old_events]
QED

Triviality csg_retract[simp]:
  OUTL o INL = I
Proof simp[FUN_EQ_THM]
QED

Theorem csg_old_image:
  csg_old_state st <=> ?old. st = cst_state INL old
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `cst_state OUTL st` >> metis_tac[csg_old_roundtrip])
  >> strip_tac >> gvs[] >> REWRITE_TAC[GSYM csg_old_roundtrip] >>
     simp[]
QED

(* Postconditions see the exact status, resulting history, trace, and budget,
   including pauses, refusals and missing cuts. *)
Definition cst_triple_def:
  cst_triple read act pre p post <=>
  !st. pre st ==> post (cs_eval read act p st)
End

Theorem csg_obligations:
  cst_triple (csg_read read nr) (csg_act act ab ba bb) pre p post <=>
  cst_triple read act (pre o cst_state INL) p (post o cst_result INL) /\
  (!st. ~csg_old_state st /\ pre st ==>
        post (cs_eval (csg_read read nr) (csg_act act ab ba bb) p st))
Proof
  simp[cst_triple_def] >> eq_tac >> strip_tac
  >- (conj_tac >- (rpt strip_tac >> first_x_assum (qspec_then `cst_state INL st` mp_tac) >>
                   simp[csg_embedded_eval]) >> simp[])
  >> rpt strip_tac >> Cases_on `csg_old_state st` >> gvs[csg_old_image,csg_embedded_eval]
QED

(* Coinciding frame images must agree on observable fields, and each
   live/selected pair must make the same decision in the quotient.
   A successful operation may return different original frames whose
   images agree. A refusal retains its particular underlying error. *)
Definition cst_merge_compatible_def:
  cst_merge_compatible f (read:'s -> num -> num option) (act:'s -> 's -> 'a -> 'e + 's) <=>
  (!s t. f s = f t ==> !i. read s i = read t i) /\
  (!s t u v. f s = f t /\ f u = f v ==>
     !op. SUM_MAP I f (act s u op) = SUM_MAP I f (act t v op))
End

(* The caller supplies a partial section as data. It can be a table, a
   canonicalizer, or a trusted vat lookup. A missing preimage authorizes
   fallback only outside the old image. *)
Definition cst_pick_ok_def:
  cst_pick_ok f pick <=>
    (!s. ?t. pick (f s) = SOME t /\ f t = f s) /\
    (!y t. pick y = SOME t ==> f t = y)
End

Definition cst_merge_read_def:
  cst_merge_read pick old outside y =
    case pick y of NONE => outside y | SOME t => old t
End

Definition cst_merge_act_def:
  cst_merge_act f pick act outside y z op =
    case (pick y,pick z) of
      (SOME s,SOME t) => SUM_MAP I f (act s t op)
    | _ => outside y z op
End

Triviality cst_pick_point:
  cst_pick_ok f pick ==> !s. ?u. pick (f s) = SOME u /\ f u = f s
Proof simp[cst_pick_ok_def]
QED

Triviality cst_merge_read_image:
  cst_merge_compatible f read act /\ cst_pick_ok f pick ==>
  cst_merge_read pick read rd (f s) i = read s i
Proof
  strip_tac >> drule cst_pick_point >>
  disch_then (qx_choose_then `u` strip_assume_tac o Q.SPEC `s`) >>
  simp[cst_merge_read_def] >>
  fs[cst_merge_compatible_def] >>
  qpat_x_assum `!a b. _ ==> !i. _` (qspecl_then [`u`,`s`] mp_tac) >> simp[]
QED

Triviality cst_merge_act_image:
  cst_merge_compatible f read act /\ cst_pick_ok f pick ==>
  cst_merge_act f pick act run (f s) (f t) op = SUM_MAP I f (act s t op)
Proof
  strip_tac >> drule cst_pick_point >>
  disch_then (fn th =>
     (qx_choose_then `u` strip_assume_tac (Q.SPEC `s` th)) THEN
     (qx_choose_then `v` strip_assume_tac (Q.SPEC `t` th))) >>
  simp[cst_merge_act_def] >>
  fs[cst_merge_compatible_def] >>
  qpat_x_assum `!a b c d. _ ==> !op. _` (qspecl_then [`u`,`s`,`v`,`t`] mp_tac) >> simp[]
QED

Theorem cst_merge_section:
  cst_merge_compatible f read act /\ cst_pick_ok f pick ==>
  !p st. cs_eval (cst_merge_read pick read rd) (cst_merge_act f pick act run) p (cst_state f st) =
         cst_result f (cs_eval read act p st)
Proof
  strip_tac >> irule cst_eval >> metis_tac[cst_merge_read_image,cst_merge_act_image]
QED

Theorem cst_merge_fallback:
  cst_pick_ok f pick ==>
  ((!s. f s <> y) ==> cst_merge_read pick read rd y = rd y) /\
  (((!s. f s <> y) \/ (!t. f t <> z)) ==>
   cst_merge_act f pick act run y z op = run y z op)
Proof
  rw[cst_pick_ok_def] >> Cases_on `pick y` >>
  fs[cst_merge_read_def,cst_merge_act_def] >>
  Cases_on `pick z` >> fs[] >> metis_tac[]
QED

Theorem cst_merge_necessary:
  (!p st. cs_eval read' act' p (cst_state f st) = cst_result f (cs_eval read act p st)) ==>
  cst_merge_compatible f read act
Proof
  rw[cst_eval_iff,cst_merge_compatible_def] >> metis_tac[]
QED

Definition cst_image_pick_def:
  cst_image_pick f y = if (?x. f x = y) then SOME (@x. f x = y) else NONE
End

Theorem cst_image_pick_ok:
  cst_pick_ok f (cst_image_pick f)
Proof
  rw[cst_pick_ok_def,cst_image_pick_def] >> metis_tac[SELECT_AX]
QED

Theorem cst_merge_exists_iff:
  ((?read' act'. !p st. cs_eval read' act' p (cst_state f st) =
                    cst_result f (cs_eval read act p st)) <=>
   cst_merge_compatible f read act)
Proof
  eq_tac >- metis_tac[cst_merge_necessary] >>
  strip_tac >> qexists_tac `cst_merge_read (cst_image_pick f) read (K (K NONE))` >>
  qexists_tac `cst_merge_act f (cst_image_pick f) act (K (K (K ARB)))` >>
  metis_tac[cst_merge_section,cst_image_pick_ok]
QED
