Theory scopedTraceEliminationRegistry
Ancestors alist sorting list rich_list option pair

(* A settlement receipt lists all sources for its row planner. The planner
   selects either a leaf result, or a parent and an instruction for extending
   the returned trail. Authentication, residual decoding, missing cases and
   the choice of branch belong to the two supplied receiver functions. *)
Datatype:
  str_view = STRStop 'r | STRNext 'k num 'e
End
Definition str_read_def:
  str_read lookup sources plan gap key label =
    case lookup key of NONE => ([key],STRStop (gap key label)) | SOME record =>
    let ids = sources record label in
    (key::ids,
     case FIND (λk. lookup k = NONE) ids of
       SOME absent => STRStop (gap absent label)
     | NONE => plan record label (MAP (λk. THE (lookup k)) ids))
End
Definition str_agree_def:
  str_agree old fresh xs <=> !k. MEM k xs ==> old k = fresh k
End

Triviality str_fetch_agrees:
  !ids. str_agree old fresh ids ==>
    FIND (λk. old k = NONE) ids = FIND (λk. fresh k = NONE) ids /\
    MAP (λk. THE (old k)) ids = MAP (λk. THE (fresh k)) ids
Proof Induct >> simp[str_agree_def,FIND_thm] >> metis_tac[]
QED
Theorem str_read_agrees:
  str_agree old fresh (FST (str_read old sources plan gap key label)) ==>
    str_read old sources plan gap key label = str_read fresh sources plan gap key label
Proof
  Cases_on `old key` >> simp[str_read_def,LET_THM,str_agree_def] >> strip_tac >>
  simp[] >> `fresh key = SOME x` by metis_tac[] >>
  `str_agree old fresh (sources x label)` by (simp[str_agree_def] >> metis_tac[]) >>
  drule str_fetch_agrees >> simp[]
QED
Definition str_visit_def:
  str_visit read blocked extend 0 seen key label = ([],blocked) /\
  str_visit read blocked extend (SUC n) seen key label =
    if MEM key seen then ([],blocked) else
    let (used,edge) = read key label in
    case edge of STRStop result => (used,result)
      | STRNext parent row via =>
        let (deps,out) = str_visit read blocked extend n (key::seen) parent row in
        (used ++ deps,extend via out)
End
Definition str_trace_def:
  str_trace lookup sources plan gap blocked extend fuel key label =
    str_visit (str_read lookup sources plan gap) blocked extend fuel [] key label
End

(* A receiver can insert, reorder, or revoke records outside this footprint.
   It consists of every visited subject and the declared sources reloaded by
   its planner, even if the queried row ultimately follows only one parent. *)
Theorem str_walk_agrees:
  !fuel seen id l.
   str_agree old fresh (FST (str_visit (str_read old sources plan gap) blocked extend fuel seen id l)) ==>
   str_visit (str_read old sources plan gap) blocked extend fuel seen id l =
   str_visit (str_read fresh sources plan gap) blocked extend fuel seen id l
Proof
  qabbrev_tac `left = str_read old sources plan gap` >>
  qabbrev_tac `right = str_read fresh sources plan gap` >>
  `!id l. str_agree old fresh (FST (left id l)) ==> left id l = right id l`
    by (simp[Abbr `left`,Abbr `right`,str_read_agrees]) >>
  Induct >> simp[str_visit_def] >> rpt gen_tac >>
  Cases_on `MEM id seen` >> simp[] >>
  Cases_on `left id l` >> Cases_on `r` >> simp[LET_THM]
  >- (strip_tac >> `right id l = (q,STRStop r')` by metis_tac[FST] >> simp[]) >>
  rename1 `left id l = (deps,STRNext parent row edge)` >>
  Cases_on `str_visit left blocked extend fuel (id::seen) parent row` >>
  rename1 `str_visit left blocked extend fuel (id::seen) parent row = (rest,result)` >>
  simp[LET_THM] >> strip_tac >>
  `str_agree old fresh deps /\ str_agree old fresh rest` by fs[str_agree_def] >>
  `right id l = (deps,STRNext parent row edge)` by metis_tac[FST] >>
  `str_visit right blocked extend fuel (id::seen) parent row = (rest,result)` by metis_tac[FST] >>
  simp[]
QED

Theorem str_addressed_siblings:
  str_agree old fresh (FST (str_trace old sources plan gap blocked extend fuel key label)) ==>
   str_trace old sources plan gap blocked extend fuel key label =
   str_trace fresh sources plan gap blocked extend fuel key label
Proof simp[str_trace_def,str_walk_agrees]
QED

Theorem str_registry_order:
  ALL_DISTINCT (MAP FST records) /\ PERM records arrivals ==>
  str_trace (ALOOKUP records) sources plan gap blocked extend fuel key label =
  str_trace (ALOOKUP arrivals) sources plan gap blocked extend fuel key label
Proof
  strip_tac >> `ALOOKUP records = ALOOKUP arrivals` by
    (irule ALOOKUP_ALL_DISTINCT_PERM_same >> simp[] >> metis_tac[PERM_MAP,PERM_LIST_TO_SET]) >>
  simp[]
QED
Theorem str_unaddressed_delivery:
  ~MEM id (FST (str_trace (ALOOKUP log) sources plan gap blocked extend fuel key label)) ==>
  str_trace (ALOOKUP ((id,record)::log)) sources plan gap blocked extend fuel key label =
  str_trace (ALOOKUP log) sources plan gap blocked extend fuel key label
Proof
  strip_tac >> sym_tac >> irule str_addressed_siblings >>
  simp[str_agree_def,ALOOKUP_def] >> metis_tac[]
QED

(* The planner at 10 consults both immutable source records before
   following source 1. Omitting cited sibling 2 prevents even this path;
   a different order and an extra unrelated delivery do not. *)
Theorem str_cited_sibling_gap:
  let sources = λ(r:num) (label:num). if r = 10 then [1n;2] else [];
      plan = λr label (records:num list). if r = 10 then STRNext 1n label (0n:num)
                                         else STRStop (SOME r);
      trace = λrows. str_trace (ALOOKUP rows) sources plan (λid label. NONE) NONE (λe v. v) 2 10 4
  in trace [(10,10);(1,7);(2,8)] = ([10;1;2;1],SOME 7) /\
     trace [(2,8);(17,99);(1,7);(10,10)] = ([10;1;2;1],SOME 7) /\
     trace [(10,10);(1,7)] = ([10;1;2],NONE)
Proof EVAL_TAC
QED
