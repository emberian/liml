Theory capsuleObservation
Ancestors
  capsuleResult capsuleWire capsuleWords openImage list option pair arithmetic

(* A result has a short status header followed by the exact chronological
   event frame. The single-word bad-image response carries no events. *)
Definition oi_status_words_def:
  oi_status_words OIBad = [2n] /\
  oi_status_words (OIEdit n) = [3;n] /\
  oi_status_words (OIStale n) = [4;n] /\
  oi_status_words (OIParked pc k) = [5;pc;k] /\
  oi_status_words (OIYield pc) = [6;pc] /\
  oi_status_words (OIValue pc v) = [1;pc;v] /\
  oi_status_words (OIWrote pc g v) = [7;pc;g;v] /\
  oi_status_words (OIDenied pc g) = [0;pc;g]
End

Definition oi_read_status_def:
  oi_read_status [] = NONE /\
  oi_read_status (tag::ws) =
    if tag = 2 then SOME (OIBad,ws)
    else if tag = 3 then (case ws of n::s => SOME (OIEdit n,s) | _ => NONE)
    else if tag = 4 then (case ws of n::s => SOME (OIStale n,s) | _ => NONE)
    else if tag = 5 then (case ws of p::k::s => SOME (OIParked p k,s) | _ => NONE)
    else if tag = 6 then (case ws of p::s => SOME (OIYield p,s) | _ => NONE)
    else if tag = 1 then (case ws of p::v::s => SOME (OIValue p v,s) | _ => NONE)
    else if tag = 7 then (case ws of p::g::v::s => SOME (OIWrote p g v,s) | _ => NONE)
    else if tag = 0 then (case ws of p::g::s => SOME (OIDenied p g,s) | _ => NONE)
    else NONE
End

Theorem oi_read_status_exact:
  oi_read_status ws = SOME (out,tail) <=> ws = oi_status_words out ++ tail
Proof
  reverse eq_tac >- (rw[] >> Cases_on `out` >> simp[oi_read_status_def,oi_status_words_def]) >>
  Cases_on `ws` >> simp[oi_read_status_def,AllCaseEqs()] >>
  strip_tac >> gvs[oi_status_words_def]
QED

Definition oi_observe_def:
  oi_observe ws =
    case oi_read_status ws of NONE => NONE | SOME (out,s) =>
      if out = OIBad then (if NULL s then SOME (OIBad,[]) else NONE)
      else case oi_read_block oi_read_event s of
             SOME (tape,[]) => SOME (out,tape)
           | _ => NONE
End

Triviality event_block_exact:
  oi_read_block oi_read_event s = SOME (tape,[]) <=>
  s = oi_write_block oi_write_event tape
Proof
  `!ws ev rest. oi_read_event ws = SOME (ev,rest) <=> ws = oi_write_event ev ++ rest`
     by simp[oi_event_exact] >>
  pop_assum (fn th => simp[MATCH_MP oi_block_exact th])
QED

Triviality status_result:
  oi_result (out,tape) =
  oi_status_words out ++ (if out = OIBad then [] else oi_write_block oi_write_event tape)
Proof
  Cases_on `out` >> simp[oi_result_def,oi_status_words_def,oi_write_block_def,oi_pack_events_def]
QED

Triviality status_round:
  oi_read_status (oi_status_words out ++ s) = SOME (out,s)
Proof simp[oi_read_status_exact]
QED

Triviality events_round:
  oi_read_block oi_read_event (oi_write_block oi_write_event tape) = SOME (tape,[])
Proof simp[event_block_exact]
QED

Theorem oi_observe_exact:
  oi_observe ws = SOME (out,tape) <=>
  (out = OIBad ==> tape = []) /\ ws = oi_result (out,tape)
Proof
  reverse eq_tac
  >- (Cases_on `out = OIBad` >> strip_tac >> gvs[status_result] >>
      simp[oi_observe_def,status_round,events_round,oi_status_words_def,oi_read_status_def])
  >> Cases_on `oi_read_status ws` >- simp[oi_observe_def] >>
     PairCases_on `x` >> Cases_on `x0 = OIBad` >>
     simp[oi_observe_def,AllCaseEqs()] >> strip_tac >>
     gvs[oi_read_status_exact,event_block_exact,status_result,NULL_EQ]
QED

Theorem oi_observe_result:
  oi_observe (oi_result (out,tape)) = SOME (out,if out = OIBad then [] else tape)
Proof
  Cases_on `out = OIBad` >> simp[oi_observe_exact,oi_result_def]
QED

(* All clock bits, keys and answers remain observable. The constructor
   OIBad deliberately collapses all input tapes to one empty response. *)
Theorem oi_result_injective:
  oi_result (out,tape) = oi_result (other,more) <=>
  out = other /\ (out = OIBad \/ tape = more)
Proof
  reverse eq_tac >- (strip_tac >> gvs[oi_result_def]) >>
  disch_then (mp_tac o AP_TERM “oi_observe”) >>
  Cases_on `out = OIBad` >> Cases_on `other = OIBad` >> gvs[oi_observe_result]
QED

(* Well-formed images only move to bounded addresses. Consequently every
   actual OIBad result occurs before execution and carries the empty tape. *)
Triviality bounded_moves:
  oi_image_ok code entry /\ oi_step code facts grants pc tape = OIMove z k a b ==>
  z < LENGTH code
Proof
  simp[oi_step_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  imp_res_tac oi_fetch_member >>
  fs[oi_image_ok_def,EVERY_MEM] >> metis_tac[oi_next_bound]
QED
Triviality live_step:
  pc < LENGTH code ==> oi_step code facts grants pc tape <> OIAt OIBad
Proof
  strip_tac >> Cases_on `oi_fetch code pc`
  >- metis_tac[oi_fetch_defined,optionTheory.IS_SOME_DEF] >>
  Cases_on `x` >> simp[oi_step_def,AllCaseEqs()]
QED
Triviality live_drive:
  !fuel pc tape. oi_image_ok code entry /\ pc < LENGTH code ==>
  FST (oi_drive code facts grants fuel pc tape) <> OIBad
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  Cases_on `oi_step code facts grants pc tape` >> simp[oi_drive_def] >>
  metis_tac[live_step,bounded_moves,oi_turn_11]
QED
Triviality load_bound:
  !(tape:(num # num # bool) list) oldpc newpc n oldout newout kept.
    oi_load old new facts oldpc newpc n tape = (OILoaded oldout newout,kept) /\
    oi_image_ok new entry /\ newpc < LENGTH new ==> newout < LENGTH new
Proof
  Induct >- simp[oi_load_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[oi_load_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  Cases_on `oi_load old new facts u v (SUC n) tape` >> gvs[] >>
  metis_tac[oi_advance_bound]
QED
Theorem oi_run_bad_empty:
  oi_run old new entry saved facts grants fuel = (OIBad,tape) ==> tape = []
Proof
  reverse (Cases_on `oi_image_ok old entry /\ oi_image_ok new entry /\ ALL_DISTINCT (MAP FST facts)`)
  >- simp[oi_run_def] >>
  Cases_on `oi_load old new facts entry entry 0 saved` >>
  Cases_on `q` >> simp[oi_run_def] >> strip_tac >>
  `oi_image_ok new entry` by fs[] >>
  `entry < LENGTH new` by fs[oi_image_ok_def] >>
  mp_tac (Q.SPECL [`saved`,`entry`,`entry`,`0`,`n`,`n0`,`r`] load_bound) >>
  mp_tac (Q.INST [`code`|->`new`,`pc`|->`n0`,`tape`|->`r`] (SPEC_ALL live_drive)) >>
  simp[]
QED

Theorem oi_observe_packet:
  oi_observe (oi_wire (oi_packet old new entry saved facts grants fuel)) =
  SOME (oi_run old new entry saved facts grants fuel)
Proof
  Cases_on `oi_run old new entry saved facts grants fuel` >>
  Cases_on `q = OIBad` >> gvs[oi_wire_def,oi_observe_result] >>
  metis_tac[oi_run_bad_empty]
QED
