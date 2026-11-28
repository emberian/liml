Theory demandFrustumObserver
Ancestors demandFrustumFullAbstraction demandFrustumHandoff demandFrustum list arithmetic pair option

(* The observer chooses a new grant table and event AFTER seeing all the
   observations so far. NONE releases the image. An observer with n remaining
   exchanges sees at most n+1 public headers, including the initial open. *)
Definition gdh_observe_with_def:
  gdh_observe_with 0 choose seen frame = [TAKE 5 frame] /\
  gdh_observe_with (SUC n) choose seen frame =
    let h = TAKE 5 frame in h::
      (if gdh_held frame then
         case choose (seen ++ [h]) of
           NONE => [] | SOME (fs,event) =>
             gdh_observe_with n choose (seen ++ [h]) (gdh_send fs event frame)
       else [])
End

Theorem gdh_adaptive_sound:
  !n old l r seen. gdv_same NONE l r ==>
    gdh_observe_with n choose seen (gdh_open old l) =
    gdh_observe_with n choose seen (gdh_open old r)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  `TAKE 5 (gdh_open old l) = TAKE 5 (gdh_open old r)`
    by (simp[gdh_head] >> fs[gdv_exact,gdv_allowed_def])
  >- simp[gdh_observe_with_def] >>
  `gdh_held (gdh_open old l) = gdh_held (gdh_open old r)` by metis_tac[gdh_held_head] >>
  Cases_on `gdh_held (gdh_open old l)` >> fs[gdh_observe_with_def,LET_THM] >>
  Cases_on `choose (seen ++ [TAKE 5 (gdh_open old r)])` >> simp[] >>
  PairCases_on `x` >> simp[gdh_cold_delivery] >> metis_tac[gdh_congruence]
QED

Definition gdh_script_def:
  gdh_script schedule offset seen =
    let index = LENGTH seen - SUC offset in
      if index < LENGTH schedule then SOME (EL index schedule) else NONE
End

Triviality gdh_script_successor:
  SUC offset < LENGTH seen ==>
  gdh_script (cmd::rest) offset seen = gdh_script rest (SUC offset) seen
Proof
  rw[gdh_script_def,LET_THM] >>
  `LENGTH seen - SUC offset = SUC (LENGTH seen - SUC (SUC offset))` by decide_tac >>
  fs[]
QED

Triviality gdh_choose_later:
  !n seen frame. offset <= LENGTH seen /\
    (!history. offset < LENGTH history ==> left history = right history) ==>
    gdh_observe_with n left seen frame = gdh_observe_with n right seen frame
Proof
  Induct >> rw[gdh_observe_with_def,LET_THM] >>
  `left (seen ++ [TAKE 5 frame]) = right (seen ++ [TAKE 5 frame])` by simp[] >>
  simp[] >> Cases_on `right (seen ++ [TAKE 5 frame])` >> simp[] >>
  PairCases_on `x` >> simp[] >> first_x_assum irule >> simp[] >> decide_tac
QED

Theorem gdh_script_runs:
  !commands seen frame.
    gdh_hops commands frame =
      gdh_observe_with (LENGTH commands) (gdh_script commands (LENGTH seen)) seen frame
Proof
  Induct >> simp[gdh_hops_def,gdh_observe_with_def] >> rpt gen_tac >> Cases_on `h` >>
  rename1 `(h0,h1)::commands` >> simp[gdh_hops_def,gdh_observe_with_def,LET_THM] >>
  Cases_on `gdh_held frame` >> simp[] >>
  `gdh_script ((h0,h1)::commands) (LENGTH seen) (seen ++ [TAKE 5 frame]) =
    SOME (h0,h1)` by simp[gdh_script_def,LET_THM,ADD1] >> simp[] >>
  qpat_x_assum `!seen frame. _` (qspecl_then [`seen ++ [TAKE 5 frame]`,`gdh_send h0 h1 frame`] SUBST1_TAC) >>
  irule gdh_choose_later >> qexists_tac `SUC (LENGTH seen)` >> simp[GSYM ADD1] >>
  metis_tac[gdh_script_successor]
QED

Theorem gdh_adaptive_full_abstraction:
  gdv_same NONE l r <=>
  !n choose old. gdh_observe_with n choose [] (gdh_open old l) =
                 gdh_observe_with n choose [] (gdh_open old r)
Proof
  eq_tac >- metis_tac[gdh_adaptive_sound] >>
  strip_tac >> simp[gdh_full_abstraction] >> rpt gen_tac >>
  metis_tac[gdh_script_runs]
QED
