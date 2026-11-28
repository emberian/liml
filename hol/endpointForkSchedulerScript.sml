Theory endpointForkScheduler
Ancestors endpointObservation endpointCustody arithmetic list option pred_set

(* T takes the next item of the left log, F the next item of the right.
   A schedule must consume both logs completely. *)
Definition ef_weave_def:
  ef_weave [] xs ys =
    (if xs = [] /\ ys = [] then SOME [] else NONE) /\
  ef_weave (s::ss) xs ys =
    (if s then
       case xs of [] => NONE | h::rest => OPTION_MAP (CONS h) (ef_weave ss rest ys)
     else
       case ys of [] => NONE | h::rest => OPTION_MAP (CONS h) (ef_weave ss xs rest))
End

Definition ef_room_def:
  ef_room h other <=> DISJOINT (eo_writes [h]) (eo_access other)
End

Theorem ef_room_cases[simp]:
  ef_room (EOPeek k n) other /\
  (ef_room (EOConsume t) other <=> t.ec_endpoint NOTIN eo_access other)
Proof simp[ef_room_def]
QED

Definition ef_safe_def:
  (ef_safe [] xs ys <=> xs = [] /\ ys = []) /\
  (ef_safe (s::ss) xs ys <=>
    if s then
      case xs of [] => F | h::rest => ef_room h ys /\ ef_safe ss rest ys
    else
      case ys of [] => F | h::rest => ef_room h xs /\ ef_safe ss xs rest)
End

Definition ef_play_def:
  ef_play live delta ss xs ys b =
    case ef_weave ss xs ys of NONE => NONE | SOME zs => eo_run live delta zs b
End

Theorem ef_play_nil[simp]:
  ef_play live delta [] xs ys b =
    if xs = [] /\ ys = [] then SOME b else NONE
Proof rw[ef_play_def,ef_weave_def] >> simp[eo_run_def]
QED

Theorem ef_play_empty_side[simp]:
  ef_play live delta (T::ss) [] ys b = NONE /\
  ef_play live delta (F::ss) xs [] b = NONE
Proof simp[ef_play_def,ef_weave_def]
QED

Theorem ef_play_left:
  ef_play live delta (T::ss) (h::xs) ys b = SOME z <=>
  ?c. eo_step live delta h b = SOME c /\ ef_play live delta ss xs ys c = SOME z
Proof
  Cases_on `ef_weave ss xs ys` >> simp[ef_play_def,ef_weave_def,eo_run_cons]
QED

Theorem ef_play_right:
  ef_play live delta (F::ss) xs (h::ys) b = SOME z <=>
  ?c. eo_step live delta h b = SOME c /\ ef_play live delta ss xs ys c = SOME z
Proof
  Cases_on `ef_weave ss xs ys` >> simp[ef_play_def,ef_weave_def,eo_run_cons]
QED

Theorem ef_weave_swap:
  !ss xs ys. ef_weave (MAP (λs. ~s) ss) ys xs = ef_weave ss xs ys
Proof
  Induct >- simp[ef_weave_def,CONJ_COMM] >>
  Cases_on `h` >> Cases_on `xs` >> Cases_on `ys` >> simp[ef_weave_def]
QED

Theorem ef_play_swap:
  ef_play live delta (MAP (λs. ~s) ss) ys xs b = ef_play live delta ss xs ys b
Proof simp[ef_play_def,ef_weave_swap]
QED

Triviality ef_step_mono:
  eo_step live delta h b = SOME a ==> ec_stamp b k <= ec_stamp a k
Proof
  strip_tac >>
  `eo_run live delta [h] b = SOME a` by simp[eo_run_cons,eo_run_def] >>
  `ec_stamp a k = ec_stamp b k +
    LENGTH (FILTER (λt. t.ec_endpoint = k) (eo_consumes [h]))` by metis_tac[eo_stamp_trace] >>
  decide_tac
QED

Triviality ef_step_same_start:
  eo_step live delta h b = SOME a /\ eo_step live delta h c = SOME d ==>
  ec_stamp b (eo_key h) = ec_stamp c (eo_key h)
Proof
  strip_tac >>
  `eo_run live delta [h] b = SOME a /\ eo_run live delta [h] c = SOME d`
      by simp[eo_run_cons,eo_run_def] >>
  `eo_key h IN eo_access [h]` by simp[] >> metis_tac[eo_first_epoch]
QED

Triviality ef_step_other:
  eo_step live delta h b = SOME a /\ k <> eo_key h ==> ec_stamp a k = ec_stamp b k
Proof
  Cases_on `h` >- (simp[] >> rw[] >> gvs[]) >>
  simp[] >> metis_tac[ec_step_other,ec_stamp_def]
QED

(* The isolated right continuation can never catch up an epoch deficit
   on a slot it still cites. Its own step checks that precise old stamp
   before updating it; all left steps can only widen the deficit. *)
Theorem ef_future_excludes_advanced:
  !ss xs ys actual private.
    ef_play live delta ss xs ys actual = SOME final /\
    eo_run live delta ys private = SOME right /\
    ec_stamp private k < ec_stamp actual k ==> k NOTIN eo_access ys
Proof
  Induct >- (simp[] >> rpt gen_tac >> BasicProvers.every_case_tac >> gvs[]) >>
  Cases_on `h` >> rpt gen_tac
  >- (Cases_on `xs` >> simp[ef_play_left] >> rpt strip_tac >>
      `ec_stamp actual k <= ec_stamp c k` by metis_tac[ef_step_mono] >>
      metis_tac[LESS_LESS_EQ_TRANS])
  >- (Cases_on `ys` >> simp[ef_play_right,eo_run_cons] >> rpt strip_tac >>
      `ec_stamp actual (eo_key h) = ec_stamp private (eo_key h)`
        by metis_tac[ef_step_same_start] >>
      `k <> eo_key h` by (strip_tac >> gvs[]) >>
      metis_tac[ef_step_other])
QED

Triviality ef_room_necessary:
  eo_step live delta h b = SOME c /\ ef_play live delta ss xs ys c = SOME final /\
  eo_run live delta ys b = SOME right ==> ef_room h ys
Proof
  Cases_on `h` >> simp[] >> rpt strip_tac >>
  `ec_stamp c e.ec_endpoint = ec_stamp b e.ec_endpoint + 1`
    by metis_tac[ec_step_epoch] >>
  `ec_stamp b e.ec_endpoint < ec_stamp c e.ec_endpoint` by decide_tac >>
  metis_tac[ef_future_excludes_advanced]
QED

Triviality ef_room_right_necessary:
  eo_step live delta h b = SOME c /\ ef_play live delta ss xs ys c = SOME final /\
  eo_run live delta xs b = SOME left ==> ef_room h xs
Proof
  strip_tac >>
  `ef_play live delta (MAP (λs. ~s) ss) ys xs c = SOME final` by simp[ef_play_swap] >>
  metis_tac[ef_room_necessary]
QED

Triviality ef_room_transfers:
  eo_step live delta h b = SOME c /\ eo_run live delta ys b = SOME right /\
  ef_room h ys ==> ?r. eo_run live delta ys c = SOME r
Proof
  simp[ef_room_def] >> strip_tac >>
  `eo_run live delta [h] b = SOME c` by simp[eo_run_cons,eo_run_def] >>
  metis_tac[eo_serial_overlay]
QED

Theorem ef_safe_exact:
  !ss xs ys b left right.
    eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right ==>
    (ef_safe ss xs ys <=> ?final. ef_play live delta ss xs ys b = SOME final)
Proof
  Induct >- (simp[ef_safe_def] >> rpt gen_tac >> BasicProvers.every_case_tac >> gvs[]) >>
  Cases_on `h` >> rpt gen_tac
  >- (Cases_on `xs` >- simp[ef_safe_def] >>
      rename1 `h::rest` >>
      Cases_on `eo_step live delta h b` >> simp[eo_run_def,ef_safe_def,ef_play_left] >>
      rename1 `eo_step live delta h b = SOME c` >> strip_tac >>
      eq_tac >> strip_tac
      >- (`?r. eo_run live delta ys c = SOME r` by metis_tac[ef_room_transfers] >>
          first_x_assum (qspecl_then [`rest`,`ys`,`c`,`left`,`r`] mp_tac) >> simp[]) >>
      `ef_room h ys` by metis_tac[ef_room_necessary] >>
      `?r. eo_run live delta ys c = SOME r` by metis_tac[ef_room_transfers] >>
      first_x_assum (qspecl_then [`rest`,`ys`,`c`,`left`,`r`] mp_tac) >> simp[])
  >- (Cases_on `ys` >- simp[ef_safe_def] >>
      rename1 `h::rest` >>
      Cases_on `eo_step live delta h b` >> simp[eo_run_def,ef_safe_def,ef_play_right] >>
      rename1 `eo_step live delta h b = SOME c` >> strip_tac >>
      eq_tac >> strip_tac
      >- (`?l. eo_run live delta xs c = SOME l` by metis_tac[ef_room_transfers] >>
          first_x_assum (qspecl_then [`xs`,`rest`,`c`,`l`,`right`] mp_tac) >> simp[]) >>
      `ef_room h xs` by metis_tac[ef_room_right_necessary] >>
      `?l. eo_run live delta xs c = SOME l` by metis_tac[ef_room_transfers] >>
      first_x_assum (qspecl_then [`xs`,`rest`,`c`,`l`,`right`] mp_tac) >> simp[])
QED

Theorem ef_safe_operational:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right ==>
  (ef_safe ss xs ys <=>
   ?zs final. ef_weave ss xs ys = SOME zs /\ eo_run live delta zs b = SOME final)
Proof
  strip_tac >>
  `ef_safe ss xs ys <=> ?final. ef_play live delta ss xs ys b = SOME final`
    by metis_tac[ef_safe_exact] >>
  Cases_on `ef_weave ss xs ys` >> gvs[ef_play_def]
QED
