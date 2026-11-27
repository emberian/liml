Theory foliationExecution
Ancestors residentSource residentExpr residentExecution vatWire foliationClock natFrames
          list option arithmetic pred_set

(* A resident has one chronological receipt prefix for the entire operation.
   Its appended event row is a transient parameter to the rank program. *)
Definition event_row_def:
  event_row (id:num) time site group previous goalroot method arg =
    [id; time; site; group; previous; goalroot; method; arg]
End

Theorem safe_index_appended_event[local]:
  !rows ev. safe_index (rows ++ [ev]) (LENGTH rows) = SOME ev
Proof
  Induct >> simp[safe_index_def]
QED

Theorem prefix_safe_index[local]:
  !rows i ev. i < LENGTH rows ==> safe_index (rows ++ [ev]) i = safe_index rows i
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[safe_index_def]
QED

Theorem field_at_event:
  !rows ev f. read_field (rows ++ [ev]) (LENGTH rows) f =
              if f < 8 then safe_index ev f else NONE
Proof
  simp[read_field_def,safe_index_appended_event]
QED

Theorem field_before_event:
  !rows i ev f. i < LENGTH rows ==>
    read_field (rows ++ [ev]) i f = read_field rows i f
Proof
  simp[read_field_def,prefix_safe_index]
QED

Definition rank_events_def:
  rank_events eval [] = SOME ([]:(num # num) list) /\
  rank_events eval ((id,event)::more) =
    OPTION_BIND (eval event)
      (\n. OPTION_MAP (CONS (id,n)) (rank_events eval more))
End

Theorem rank_events_exact:
  !events ranks. rank_events eval events = SOME ranks <=>
     LIST_REL (\(id,event) (j,r). j = id /\ eval event = SOME r) events ranks
Proof
  Induct >> simp[rank_events_def] >>
  Cases >> Cases_on `ranks` >> simp[rank_events_def] >>
  Cases_on `eval r` >> simp[] >>
  Cases_on `rank_events eval events` >> simp[] >>
  Cases_on `h` >> simp[] >> metis_tac[]
QED

Theorem rank_events_cong:
  !events. (!id event. MEM (id,event) events ==> left event = right event) ==>
    rank_events left events = rank_events right events
Proof
  Induct >> simp[rank_events_def] >> Cases >> simp[rank_events_def] >>
  rpt strip_tac >>
  `left r = right r` by metis_tac[] >>
  `rank_events left events = rank_events right events` by metis_tac[] >>
  simp[]
QED

Definition rank_reply_def:
  rank_reply packet =
    case (packet:num list) of [ok;rank] => if ok = 1 then SOME rank else NONE | _ => NONE
End

Definition run_rank_def:
  run_rank rows expr event =
    let env = rows ++ [event] in
      rank_reply (vat_wire (8 :: LENGTH env :: (FLAT env ++ compile_source expr)))
End

Theorem rank_call_adequate:
  EVERY (\r. LENGTH r = 8) rows /\ LENGTH event = 8 ==>
    run_rank rows expr event = interpret (rows ++ [event]) expr
Proof
  strip_tac >>
  simp[run_rank_def,resident_wire_source] >>
  Cases_on `interpret (rows ++ [event]) expr` >> simp[rank_reply_def]
QED

Theorem rank_table_adequate:
  EVERY (\r. LENGTH r = 8) rows /\
  EVERY (\p. LENGTH (SND p) = 8) events ==>
  rank_events (run_rank rows expr) events =
  rank_events (\event. interpret (rows ++ [event]) expr) events
Proof
  rw[] >> irule rank_events_cong >>
  fs[EVERY_MEM] >> rw[] >> irule rank_call_adequate >> simp[EVERY_MEM] >> metis_tac[pairTheory.SND]
QED

Theorem ranks_ignore_unread_evidence:
  (!id ev i f. MEM (id,ev) events /\ (i,f) IN source_reads expr ==>
     read_field (rows ++ [ev]) i f = read_field (other ++ [ev]) i f) ==>
  rank_events (\ev. interpret (rows ++ [ev]) expr) events =
  rank_events (\ev. interpret (other ++ [ev]) expr) events
Proof
  strip_tac >> irule rank_events_cong >> rw[] >>
  irule interpret_reads_suffice >> metis_tac[]
QED

(* A finite table has an authorable rank expression: dispatch on the event
   ID, with ranks as ordinary literals. The zero fallback is unreachable
   on the specified event set. This witnesses expressiveness, independently
   of how a resident learns the table or represents a large policy. *)
Definition table_expr_def:
  table_expr n ([]:(num # num) list) = Number 0 /\
  table_expr n ((id,rank)::rest) =
    SelectExpr (EqualExpr (Field n 0) (Number id))
               (Number rank) (table_expr n rest)
End

Theorem interpret_table_expr:
  !rs rows ev id. safe_index ev 0 = SOME id ==>
    interpret (rows ++ [ev]) (table_expr (LENGTH rows) rs) =
    SOME (case rank_of id rs of NONE => 0 | SOME n => n)
Proof
  Induct >> simp[table_expr_def,rank_of_def,interpret_def,pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`rows`,`ev`,`id`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `rank_of id rs` >> gvs[field_at_event] >> rw[] >> gvs[]
QED

Theorem ranks_aligned[local]:
  !events rs.
    MAP FST rs = MAP FST events /\
    (!id ev r. MEM (id,ev) events /\ MEM (id,r) rs ==> eval ev = SOME r) ==>
    rank_events eval events = SOME rs
Proof
  Induct >> Cases_on `rs` >> simp[rank_events_def] >>
  Cases >> Cases_on `h` >> simp[rank_events_def] >> rpt strip_tac >>
  gvs[] >> first_x_assum irule >> simp[] >> metis_tac[]
QED

Theorem resident_realizes_table:
  !rows events rs.
    EVERY (\p. LENGTH (SND p) = 8 /\ safe_index (SND p) 0 = SOME (FST p)) events /\
    EVERY (\r. LENGTH r = 8) rows /\ ALL_DISTINCT (MAP FST rs) /\
    MAP FST rs = MAP FST events ==>
    rank_events (run_rank rows (table_expr (LENGTH rows) rs)) events = SOME rs
Proof
  rpt gen_tac >> strip_tac >> irule ranks_aligned >> simp[] >>
  rpt gen_tac >> strip_tac >>
  `LENGTH ev = 8 /\ safe_index ev 0 = SOME id` by
    (fs[EVERY_MEM] >> first_x_assum (qspec_then `(id,ev)` mp_tac) >> simp[]) >>
  `rank_of id rs = SOME r` by metis_tac[rank_some_iff,unique_clock_iff] >>
  mp_tac (Q.SPECL [`rs`,`rows`,`ev`,`id`] interpret_table_expr) >>
  simp[rank_call_adequate]
QED

(* This is exactly the host call pattern: cmd 8 once per vertex, followed
   by one cmd 9 over the entire proposed rank table and all causal edges.
   Missing reads and failed clocks return a refusal, before any installation. *)
Definition resident_cut_run_def:
  resident_cut_run rows expr events edges k =
    case rank_events (run_rank rows expr) events of
      NONE => [0]
    | SOME ranks =>
        vat_wire (9::k::LENGTH ranks::LENGTH edges::(pack_pairs ranks ++ pack_pairs edges))
End

Theorem resident_cut_correct:
  EVERY (\r. LENGTH r = 8) rows /\ EVERY (\p. LENGTH (SND p) = 8) events ==>
  resident_cut_run rows expr events edges k =
    case rank_events (\event. interpret (rows ++ [event]) expr) events of
      NONE => [0]
    | SOME ranks => if valid_clock ranks edges then 1::clock_cut k ranks else [0]
Proof
  strip_tac >> simp[resident_cut_run_def,rank_table_adequate] >>
  Cases_on `rank_events (\event. interpret (rows ++ [event]) expr) events` >>
  simp[wire_clock_cut]
QED

Theorem resident_cut_success_iff:
  EVERY (\r. LENGTH r = 8) rows /\ EVERY (\p. LENGTH (SND p) = 8) events ==>
  (resident_cut_run rows expr events edges k = 1::cut <=>
   ?rs. LIST_REL (\(id,ev) (j,r).
            j = id /\ interpret (rows ++ [ev]) expr = SOME r) events rs /\
        valid_clock rs edges /\ clock_cut k rs = cut)
Proof
  strip_tac >> simp[resident_cut_correct,GSYM rank_events_exact] >>
  Cases_on `rank_events (\ev. interpret (rows ++ [ev]) expr) events` >>
  simp[] >> rw[] >> simp[]
QED

Theorem resident_cut_contains_causes:
  EVERY (\r. LENGTH r = 8) rows /\ EVERY (\p. LENGTH (SND p) = 8) events /\
  resident_cut_run rows expr events edges k = 1::cut /\ MEM v cut /\
  TC (\parent child. MEM (parent,child) edges) u v ==> MEM u cut
Proof
  metis_tac[resident_cut_success_iff,all_cuts_lower_closed]
QED

(* The same source reads one historical calibration. Its answer names the
   site to delay by one tick relative to the previously installed clock. *)
Theorem evidence_selects_incomparable_cuts:
  let events =
    [(0,event_row 0 0 0 0 0 0 0 0); (1,event_row 1 1 11 0 1 0 0 0);
     (2,event_row 2 1 12 0 1 0 0 0); (3,event_row 3 3 0 0 3 0 0 0)] in
  let edges = [(0,1);(0,2);(1,3);(2,3)] in
  let program = AddExpr (Field 1 4) (EqualExpr (Field 1 2) (Field 0 7)) in
  resident_cut_run [[10;1;0;20;7;2;1;11]] program events edges 1 = [1;0;2] /\
  resident_cut_run [[10;1;0;20;8;2;1;12]] program events edges 1 = [1;0;1]
Proof
  EVAL_TAC
QED
(* Completeness at the object language. Every finite desired lower set can be
   produced by source, assuming the per-event input actually exposes its ID.
   An initially well-clocked history fixes the vertices and causal edges. *)
Theorem authored_clocks_realize_exact_lower_sets:
  valid_clock base edges /\ MAP FST base = MAP FST events /\
  EVERY (\row. LENGTH row = 8) rows /\
  EVERY (\p. LENGTH (SND p) = 8 /\ safe_index (SND p) 0 = SOME (FST p)) events
  ==>
  ((?expr k. resident_cut_run rows expr events edges k =
               1::FILTER keep (MAP FST events)) <=>
   (!p c. MEM (p,c) edges /\ keep c ==> keep p))
Proof
  strip_tac >>
  `EVERY (\p. LENGTH (SND p) = 8) events` by fs[EVERY_MEM] >>
  eq_tac
  >- (rpt strip_tac >>
      `?i j. rank_of p base = SOME i /\ rank_of c base = SOME j /\ i < j`
        by metis_tac[valid_clock_exact] >>
      `MEM c (MAP FST events)` by metis_tac[rank_none_iff,NOT_SOME_NONE] >>
      `TC (\x y. MEM (x,y) edges) p c`
        by (irule (CONJUNCT1 (Q.ISPEC `\x y. MEM (x,y) (edges:(num # num) list)`
                                      relationTheory.TC_RULES)) >> simp[]) >>
      `MEM c (FILTER keep (MAP FST events))` by simp[MEM_FILTER] >>
      `MEM p (FILTER keep (MAP FST events))`
        by (mp_tac (Q.INST [`u` |-> `p`, `v` |-> `c`,
                  `cut` |-> `FILTER keep (MAP FST events)`] resident_cut_contains_causes) >>
            simp[]) >>
      fs[MEM_FILTER])
  >> strip_tac >>
  `?other k. MAP FST other = MAP FST base /\ valid_clock other edges /\
        clock_cut k other = FILTER keep (MAP FST base)`
    by metis_tac[lower_sets_are_exact_cuts] >>
  `ALL_DISTINCT (MAP FST other)` by metis_tac[valid_clock_exact] >>
  `rank_events (run_rank rows (table_expr (LENGTH rows) other)) events = SOME other`
    by (irule resident_realizes_table >> simp[]) >>
  map_every qexists_tac [`table_expr (LENGTH rows) other`,`k`] >>
  simp[resident_cut_run_def,wire_clock_cut]
QED
