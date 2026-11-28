Theory endpointCustody
Ancestors arithmetic list option pair pred_set

(* Each occupied endpoint retains its last epoch and session, including
   after a session closes. A citation reads the head at its current cut. *)
Datatype:
  ec_head = <| ec_owner : num; ec_epoch : num; ec_session : 's |>
End

Datatype:
  ec_intent = ECDelegate num | ECAdvance 'i
End

Datatype:
  ec_turn = <| ec_endpoint : num; ec_actor : num; ec_expect : num;
               ec_action : 'i ec_intent |>
End

Definition ec_effect_def:
  ec_effect delta (ECDelegate owner) h = SOME (owner,h.ec_session) /\
  ec_effect delta (ECAdvance input) h =
    OPTION_MAP (λs. (h.ec_owner,s)) (delta h.ec_session input)
End

Definition ec_step_def:
  ec_step live delta t b =
    case b t.ec_endpoint of NONE => NONE | SOME h =>
      if live h.ec_session /\ t.ec_actor = h.ec_owner /\ t.ec_expect = h.ec_epoch then
        OPTION_MAP (λ(owner,s) k.
          if k = t.ec_endpoint then
            SOME <| ec_owner := owner; ec_epoch := SUC h.ec_epoch; ec_session := s |>
          else b k) (ec_effect delta t.ec_action h)
      else NONE
End

Definition ec_run_def:
  ec_run live delta [] b = SOME b /\
  ec_run live delta (t::ts) b =
    case ec_step live delta t b of NONE => NONE | SOME c => ec_run live delta ts c
End

Definition ec_footprint_def:
  ec_footprint ts = set (MAP (λt. t.ec_endpoint) ts)
End

Definition ec_overlay_def:
  ec_overlay P b frame k = if k IN P then b k else frame k
End

Definition ec_stamp_def:
  ec_stamp b k = case b k of NONE => 0 | SOME h => h.ec_epoch
End

Theorem ec_step_exact:
  ec_step live delta t b = SOME after <=>
  ?h owner s. b t.ec_endpoint = SOME h /\ live h.ec_session /\
    t.ec_actor = h.ec_owner /\ t.ec_expect = h.ec_epoch /\
    ec_effect delta t.ec_action h = SOME (owner,s) /\
    after = (λk. if k = t.ec_endpoint then
                SOME <| ec_owner := owner; ec_epoch := SUC h.ec_epoch; ec_session := s |>
              else b k)
Proof
  Cases_on `b t.ec_endpoint` >> simp[ec_step_def] >>
  Cases_on `ec_effect delta t.ec_action x` >> simp[] >>
  PairCases_on `x'` >> simp[] >> rw[] >> metis_tac[]
QED

Theorem ec_run_cons:
  ec_run live delta (t::ts) b = SOME after <=>
  ?mid. ec_step live delta t b = SOME mid /\ ec_run live delta ts mid = SOME after
Proof Cases_on `ec_step live delta t b` >> simp[ec_run_def]
QED

Theorem ec_delegate_exact:
  b t.ec_endpoint = SOME h /\ t.ec_action = ECDelegate newOwner ==>
  (ec_step live delta t b = SOME after <=>
   live h.ec_session /\ t.ec_actor = h.ec_owner /\ t.ec_expect = h.ec_epoch /\
   after = (λk. if k = t.ec_endpoint then
             SOME <| ec_owner := newOwner; ec_epoch := SUC h.ec_epoch; ec_session := h.ec_session |>
           else b k))
Proof strip_tac >> simp[ec_step_exact,ec_effect_def]
QED

Theorem ec_advance_exact:
  b t.ec_endpoint = SOME h /\ t.ec_action = ECAdvance input ==>
  (ec_step live delta t b = SOME after <=>
   live h.ec_session /\ t.ec_actor = h.ec_owner /\ t.ec_expect = h.ec_epoch /\
   ?s. delta h.ec_session input = SOME s /\
       after = (λk. if k = t.ec_endpoint then
                  SOME <| ec_owner := h.ec_owner; ec_epoch := SUC h.ec_epoch; ec_session := s |>
                else b k))
Proof strip_tac >> Cases_on `delta h.ec_session input` >> simp[ec_step_exact,ec_effect_def]
QED

Theorem ec_run_append:
  !xs b. ec_run live delta (xs ++ ys) b = SOME after <=>
         ?mid. ec_run live delta xs b = SOME mid /\ ec_run live delta ys mid = SOME after
Proof Induct >- simp[ec_run_def] >> simp[ec_run_cons] >> metis_tac[]
QED

Theorem ec_step_epoch:
  ec_step live delta t b = SOME after ==>
  ec_stamp b t.ec_endpoint = t.ec_expect /\
  ec_stamp after k = ec_stamp b k + (if k = t.ec_endpoint then 1 else 0)
Proof
  simp[ec_step_exact] >> strip_tac >> gvs[] >>
  Cases_on `k = t.ec_endpoint` >> gvs[ec_stamp_def]
QED

Theorem ec_stamp_trace:
  !ts b after. ec_run live delta ts b = SOME after ==>
    ec_stamp after k = ec_stamp b k + LENGTH (FILTER (λt. t.ec_endpoint = k) ts)
Proof
  Induct >- simp[ec_run_def] >> simp[ec_run_cons] >> rpt strip_tac >>
  `ec_stamp after k = ec_stamp mid k + LENGTH (FILTER (λt. t.ec_endpoint = k) ts)`
    by metis_tac[] >>
  `ec_stamp mid k = ec_stamp b k + (if k = h.ec_endpoint then 1 else 0)`
    by metis_tac[ec_step_epoch] >>
  Cases_on `h.ec_endpoint = k` >> gvs[] >> decide_tac
QED

Theorem ec_footprint_cons[simp]:
  ec_footprint [] = {} /\ ec_footprint (t::ts) = t.ec_endpoint INSERT ec_footprint ts
Proof simp[ec_footprint_def]
QED

(* The first turn at k reads exactly the originally expected epoch. *)
Theorem ec_first_epoch:
  !ts b after c next. ec_run live delta ts b = SOME after /\
                      ec_run live delta ts c = SOME next /\ k IN ec_footprint ts ==>
                      ec_stamp b k = ec_stamp c k
Proof
  Induct >> simp[ec_run_cons] >> rpt gen_tac >> strip_tac >>
  Cases_on `k = h.ec_endpoint` >> gvs[] >> metis_tac[ec_step_epoch,ADD_0]
QED

Theorem ec_step_other:
  ec_step live delta t b = SOME after /\ k <> t.ec_endpoint ==> after k = b k
Proof simp[ec_step_exact] >> rpt strip_tac >> gvs[]
QED

Theorem ec_untouched:
  !ts b after. ec_run live delta ts b = SOME after /\ k NOTIN ec_footprint ts ==>
               after k = b k
Proof
  Induct >- simp[ec_run_def] >> simp[ec_run_cons] >> metis_tac[ec_step_other]
QED

Triviality ec_step_frame:
  ec_step live delta t b = SOME after /\ t.ec_endpoint IN P ==>
  ec_step live delta t (ec_overlay P b frame) = SOME (ec_overlay P after frame)
Proof
  simp[ec_step_exact,ec_overlay_def] >> rpt strip_tac >> gvs[] >>
  simp[FUN_EQ_THM,ec_overlay_def] >> metis_tac[]
QED

Theorem ec_trace_frame:
  !ts b after. ec_run live delta ts b = SOME after /\ ec_footprint ts SUBSET P ==>
    ec_run live delta ts (ec_overlay P b frame) = SOME (ec_overlay P after frame)
Proof
  Induct >- simp[ec_run_def] >> simp[ec_run_cons] >> metis_tac[ec_step_frame]
QED

Theorem ec_epoch_unchanged:
  ec_run live delta ts b = SOME after ==>
  (ec_stamp after k = ec_stamp b k <=> k NOTIN ec_footprint ts)
Proof
  strip_tac >>
  `ec_stamp after k = ec_stamp b k + LENGTH (FILTER (λt. t.ec_endpoint = k) ts)`
    by metis_tac[ec_stamp_trace] >>
  simp[ec_footprint_def,LENGTH_EQ_0,FILTER_EQ_NIL,EVERY_MEM,MEM_MAP] >> metis_tac[]
QED

(* Re-reading an old citation cannot spend it again, even if ownership
   or session state has since returned to exactly the value it recorded. *)
Theorem ec_citation_spent:
  b t.ec_endpoint = SOME h /\ t.ec_expect = h.ec_epoch /\
  ec_run live delta ts b = SOME after /\ t.ec_endpoint IN ec_footprint ts ==>
  ec_step nowLive nowDelta t after = NONE
Proof
  strip_tac >> Cases_on `ec_step nowLive nowDelta t after` >> simp[] >>
  `ec_stamp after t.ec_endpoint = t.ec_expect` by metis_tac[ec_step_epoch] >>
  `ec_stamp b t.ec_endpoint = h.ec_epoch` by simp[ec_stamp_def] >>
  metis_tac[ec_epoch_unchanged]
QED

(* If one serialization succeeds, no shared first touch of the second
   trace could have observed the original epoch. *)
Theorem ec_serial_requires_disjoint:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  ec_run live delta ys left = SOME final ==> DISJOINT (ec_footprint xs) (ec_footprint ys)
Proof rw[IN_DISJOINT] >> metis_tac[ec_first_epoch,ec_epoch_unchanged]
QED

Triviality ec_serial_overlay:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  DISJOINT (ec_footprint xs) (ec_footprint ys) ==>
  ec_run live delta ys left = SOME (ec_overlay (ec_footprint ys) right left)
Proof
  strip_tac >>
  `ec_overlay (ec_footprint ys) b left = left` by
    (rw[FUN_EQ_THM,ec_overlay_def] >> fs[IN_DISJOINT] >> metis_tac[ec_untouched]) >>
  metis_tac[ec_trace_frame,SUBSET_REFL]
QED

Theorem ec_disjoint_join:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right /\
  DISJOINT (ec_footprint xs) (ec_footprint ys) ==>
  let final = ec_overlay (ec_footprint ys) right left in
    ec_run live delta (xs ++ ys) b = SOME final /\ ec_run live delta (ys ++ xs) b = SOME final
Proof
  simp[LET_THM,ec_run_append] >> strip_tac >>
  `ec_overlay (ec_footprint xs) left right = ec_overlay (ec_footprint ys) right left` by
    (rw[FUN_EQ_THM,ec_overlay_def] >> fs[IN_DISJOINT] >> metis_tac[ec_untouched]) >>
  metis_tac[ec_serial_overlay,DISJOINT_SYM]
QED

Theorem ec_serialization_exact:
  ec_run live delta xs b = SOME left /\ ec_run live delta ys b = SOME right ==>
  ((?final. ec_run live delta (xs ++ ys) b = SOME final) <=>
    DISJOINT (ec_footprint xs) (ec_footprint ys)) /\
  ((?final. ec_run live delta (xs ++ ys) b = SOME final /\
            ec_run live delta (ys ++ xs) b = SOME final) <=>
    DISJOINT (ec_footprint xs) (ec_footprint ys))
Proof
  strip_tac >>
  metis_tac[ec_run_append,ec_serial_requires_disjoint,SIMP_RULE (srw_ss()) [LET_THM] ec_disjoint_join,
            optionTheory.SOME_11]
QED
