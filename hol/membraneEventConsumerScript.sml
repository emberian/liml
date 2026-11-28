Theory membraneEventConsumer
Ancestors membraneEventHistory interactionNet sorting list option arithmetic pair alist

Datatype:
  me_kind = MEObserve | MEWithdraw | MEEdit
End

Definition me_tag_def:
  me_tag MEObserve = 0n /\ me_tag MEWithdraw = 1 /\ me_tag MEEdit = 2
End

(* Committed rows have eight words. A withdrawal has zero data words, but
   the event still has its tag and cause. A collateral edit/retraction carries
   the index of the causing binder as well. ALOOKUP selects the first match. *)
Definition me_words_def:
  me_words answerOnly (NONE : num list option) = [] /\
  me_words answerOnly (SOME row) =
    if answerOnly then DROP (LENGTH row - 1) row else row
End

Definition me_project_def:
  me_project index answerOnly cause kind reading changes =
    if index = cause then SOME (me_tag kind::cause::me_words answerOnly reading)
    else OPTION_MAP (\row. 3::cause::me_words answerOnly row) (ALOOKUP changes index)
End

Theorem me_direct_withdrawal:
  me_project i answerOnly i MEWithdraw NONE changes = SOME [1;i]
Proof simp[me_project_def,me_tag_def,me_words_def]
QED

Theorem me_indirect_withdrawal:
  i <> cause /\ ALOOKUP changes i = SOME NONE ==>
  me_project i answerOnly cause kind reading changes = SOME [3;cause]
Proof simp[me_project_def,me_words_def]
QED

Theorem me_unrelated_revision:
  me_project i answerOnly cause kind reading changes = NONE <=>
    i <> cause /\ ALOOKUP changes i = NONE
Proof Cases_on `ALOOKUP changes i` >> rw[me_project_def]
QED

Theorem me_answer_words:
  me_words T (SOME [c;b;s;w;r;m;a;x]) = [x]
Proof simp[me_words_def]
QED

(* The current graph plan decides at delivery whether the slot can react.
   A refused envelope, a lost envelope, and a pump finding that exact offer
   still pending all leave the acknowledged cursor and the backlog intact.
   The Bool schedule counts attempts reaching an intact route with a grant. *)
Definition me_backlog_def:
  me_backlog (prior:num option) xs <=>
    SORTED ($<) (MAP FST xs) /\
    EVERY (\p. case prior of NONE => T | SOME n => n < FST p) xs
End

Definition me_consume_def:
  me_consume route prior [] xs = [] /\
  me_consume route prior (allowed::later) xs =
    case xs of [] => [] | (n,x)::tail =>
      if iplan (SOME route) route allowed prior n T = 2 then
        (n,x)::me_consume route (SOME n) later tail
      else me_consume route prior later xs
End

Theorem me_current_authority:
  (iplan bound route allow prior n T = 2 <=>
   bound = SOME route /\ allow /\ (case prior of NONE => T | SOME a => a < n)) /\
  (iplan bound route allow prior n T = 0 <=>
   ~(bound = SOME route /\ allow /\ (case prior of NONE => T | SOME a => a < n)))
Proof Cases_on `prior` >> rw[iplan_def] >> gvs[]
QED

Triviality me_backlog_head:
  me_backlog prior ((n,x)::xs) ==>
    (case prior of NONE => T | SOME p => p < n) /\ me_backlog (SOME n) xs
Proof
  simp[me_backlog_def,SORTED_EQ,EVERY_MEM,MEM_MAP] >> metis_tac[]
QED

Theorem me_consume_empty[simp]:
  !schedule route prior. me_consume route prior schedule [] = []
Proof Cases >> simp[me_consume_def]
QED

(* The acknowledged outputs are the precise prefix of retained occurrences
   covered by granted attempts, including repeated values and withdrawals. *)
Theorem me_consume_exact:
  !schedule prior xs. me_backlog prior xs ==>
    me_consume route prior schedule xs = TAKE (LENGTH (FILTER I schedule)) xs
Proof
  Induct >> simp[me_consume_def] >> rpt gen_tac >>
  Cases_on `xs` >> simp[] >> Cases_on `h'` >> strip_tac >>
  imp_res_tac me_backlog_head >> Cases_on `h` >>
  gvs[iplan_def,TAKE_def]
QED

Theorem me_eventual_drain:
  me_backlog prior xs /\ LENGTH xs <= LENGTH (FILTER I schedule) ==>
  me_consume route prior schedule xs = xs
Proof simp[me_consume_exact,TAKE_LENGTH_TOO_LONG]
QED

(* A restarted pump loses its private scan position. The graph receipt, if
   any, and the start encoded into the provider's route determine its floor. *)
Definition me_floor_def:
  me_floor start NONE = start /\ me_floor start (SOME (a:num)) = MAX start a
End

Theorem me_source_prefix:
  me_consume route prior schedule (me_slice events (me_floor start prior) head) =
  TAKE (LENGTH (FILTER I schedule)) (me_slice events (me_floor start prior) head)
Proof
  irule me_consume_exact >> simp[me_backlog_def,me_slice_ordered,EVERY_MEM] >>
  Cases_on `prior` >> simp[me_floor_def] >> Cases >> simp[me_slice_mem] >> decide_tac
QED

Theorem me_source_unique:
  ALL_DISTINCT (MAP FST
    (me_consume route prior schedule (me_slice events (me_floor start prior) head)))
Proof simp[me_source_prefix,MAP_TAKE,ALL_DISTINCT_TAKE,me_slice_distinct]
QED

Theorem me_source_complete:
  LENGTH (me_slice events (me_floor start prior) head) <= LENGTH (FILTER I schedule) ==>
  me_consume route prior schedule (me_slice events (me_floor start prior) head) =
    me_slice events (me_floor start prior) head
Proof simp[me_source_prefix,TAKE_LENGTH_TOO_LONG]
QED

(* If there are no matching events in a page the scan cursor may advance
   even without a grant. Starting again at the durable acknowledgment, or
   at the saved private cursor, offers exactly the same ordered suffix. *)
Theorem me_empty_page_restart:
  ack <= scan /\ scan <= head /\ me_slice events ack scan = [] ==>
  me_slice events ack head = me_slice events scan head
Proof strip_tac >> drule_all me_slice_split >> simp[]
QED

Theorem me_first_offer:
  ack <= scan /\ scan <= through /\ through <= head /\
  me_slice events ack scan = [] /\ me_slice events scan through = (r,x)::rest ==>
  scan < r /\ r <= through /\ me_slice events ack (r-1) = [] /\
  me_slice events ack head = (r,x)::me_slice events r head /\
  me_slice events (r-1) head = (r,x)::me_slice events r head
Proof
  strip_tac >> imp_res_tac me_slice_head >>
  `scan <= r-1 /\ r-1 <= head /\ ack <= head /\ r <= through` by decide_tac >>
  `me_slice events ack (r-1) = []`
    by metis_tac[me_empty_page_restart] >>
  `me_slice events scan head = me_slice events scan through ++ me_slice events through head`
    by metis_tac[me_slice_split] >>
  `me_slice events r head = me_slice events r through ++ me_slice events through head`
    by metis_tac[me_slice_split] >>
  `me_slice events ack head = me_slice events scan head /\
   me_slice events ack head = me_slice events (r-1) head`
    by (conj_tac >> irule me_empty_page_restart >> simp[] >> decide_tac) >>
  gvs[]
QED

(* With a positive page size and an available matching revision r, an empty
   page strictly decreases the distance to r. A fixed retained finite head
   therefore needs finitely many scans between admissions. *)
Theorem me_empty_page_progress:
  0 < limit /\ scan < r /\ r <= head /\ events r = SOME x /\
  me_slice events scan (MIN head (scan + limit)) = [] ==>
  scan < MIN head (scan + limit) /\ MIN head (scan + limit) < r /\
  r - MIN head (scan + limit) < r - scan
Proof
  strip_tac >>
  `~MEM (r,x) (me_slice events scan (MIN head (scan + limit)))` by simp[] >>
  fs[me_slice_mem,MIN_DEF] >> rw[] >> gvs[] >> decide_tac
QED

Theorem me_next_fresh:
  me_slice events (me_floor start prior) head = (n,x)::xs ==>
    (case prior of NONE => T | SOME previous => previous < n)
Proof
  strip_tac >> imp_res_tac me_slice_head >> Cases_on `prior` >>
  gvs[me_floor_def] >> decide_tac
QED

(* The graph's actual receiver rechecks the binding and permission at the
   moment the queued event arrives. A denied delivery leaves both the last
   payload and its receipt untouched, so a restored pump reoffers this head. *)
Theorem me_graph_receipt:
  me_slice events (me_floor start cell.icursor) head = (n,x)::xs ==>
  ireceive allow cell (IResponse (IRoute p s k epoch birth) n (SOME x)) =
    if allow /\ ibound (s,k) cell = SOME (IRoute p s k epoch birth)
    then cell with <| icursor := SOME n; ivalue := SOME x |>
    else cell
Proof
  strip_tac >> imp_res_tac me_next_fresh >> Cases_on `cell.ipeer` >>
  simp[ireceive_def,iadmits_def,ibound_def] >> rw[] >> gvs[]
QED
