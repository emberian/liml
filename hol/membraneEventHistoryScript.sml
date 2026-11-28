Theory membraneEventHistory
Ancestors list option pair arithmetic sorting relation

(* Project one selector from the committed source. At each positive revision
   the outer option records whether this selector changed. The payload can
   itself be optional: SOME NONE records a retraction. *)
Definition me_row_def:
  me_row (events : num -> 'a option) r =
    case events r of NONE => [] | SOME x => [(r,x)]
End

Definition me_slice_def:
  me_slice events after 0 = [] /\
  me_slice events after (SUC n) =
    if after < SUC n then me_slice events after n ++ me_row events (SUC n)
    else []
End

Theorem me_slice_empty:
  through <= after ==> me_slice events after through = []
Proof Cases_on `through` >> simp[me_slice_def] >> rw[] >> decide_tac
QED

Triviality me_row_mem:
  MEM (r,x) (me_row events n) <=> r = n /\ events r = SOME x
Proof Cases_on `events n` >> Cases_on `r = n` >> gvs[me_row_def] >> metis_tac[]
QED

Theorem me_slice_mem:
  MEM (r,x) (me_slice events after through) <=>
  after < r /\ r <= through /\ events r = SOME x
Proof
  Induct_on `through` >> simp[me_slice_def] >>
  rw[MEM_APPEND,me_row_mem] >> Cases_on `r = SUC through` >> gvs[] >>
  `r <= SUC through <=> r <= through` by decide_tac >> simp[]
QED

Theorem me_slice_ordered:
  SORTED $< (MAP FST (me_slice events after through))
Proof
  Induct_on `through` >> simp[me_slice_def] >>
  rw[] >> Cases_on `events (SUC through)` >>
  simp[me_row_def,MAP_APPEND,SORTED_APPEND,MEM_MAP,EXISTS_PROD,me_slice_mem] >>
  rpt strip_tac >> gvs[] >> decide_tac
QED

Theorem me_slice_distinct:
  ALL_DISTINCT (MAP FST (me_slice events after through))
Proof
  `irreflexive ($< : num -> num -> bool)` by simp[irreflexive_def] >>
  metis_tac[SORTED_ALL_DISTINCT,transitive_LESS,me_slice_ordered]
QED

Theorem me_slice_split:
  after <= cut /\ cut <= through ==>
  me_slice events after through =
  me_slice events after cut ++ me_slice events cut through
Proof
  Induct_on `through` >- simp[me_slice_def] >> strip_tac >>
  Cases_on `cut = SUC through` >- simp[me_slice_empty] >>
  `cut <= through /\ cut < SUC through /\ after < SUC through` by decide_tac >>
  simp[me_slice_def,APPEND_ASSOC]
QED

Theorem me_slice_stable:
  (!r. after < r /\ r <= through ==> events r = updated r) ==>
  me_slice events after through = me_slice updated after through
Proof
  Induct_on `through` >- simp[me_slice_def] >> strip_tac >>
  Cases_on `after < SUC through` >> simp[me_slice_def] >>
  `events (SUC through) = updated (SUC through)` by simp[] >>
  `!r. after < r /\ r <= through ==> events r = updated r` by
    (rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  simp[me_row_def]
QED

Theorem me_slice_retraction:
  MEM (r,NONE) (me_slice events after through) <=>
  after < r /\ r <= through /\ events r = SOME NONE
Proof simp[me_slice_mem]
QED

Theorem me_slice_repeated_payload:
  after < r /\ r < s /\ s <= through /\
  events r = SOME x /\ events s = SOME x ==>
  MEM (r,x) (me_slice events after through) /\
  MEM (s,x) (me_slice events after through) /\ (r,x) <> (s,x)
Proof simp[me_slice_mem] >> decide_tac
QED

(* A retry can acknowledge every skipped revision preceding the first row.
   Acknowledging the row's own revision then leaves precisely the tail. *)
Theorem me_slice_head:
  me_slice events after through = (r,x)::rest ==>
  after < r /\ r <= through /\ me_slice events after (r-1) = [] /\
  me_slice events r through = rest
Proof
  strip_tac >>
  `MEM (r,x) (me_slice events after through)` by simp[] >>
  `after < r /\ r <= through /\ events r = SOME x` by metis_tac[me_slice_mem] >>
  `after <= r-1 /\ r-1 <= through /\ after <= r` by decide_tac >>
  `me_slice events after (r-1) = []` by
    (`me_slice events after through =
      me_slice events after (r-1) ++ me_slice events (r-1) through`
        by metis_tac[me_slice_split] >>
     Cases_on `me_slice events after (r-1)` >> gvs[] >>
     `MEM (r,x) (me_slice events after (r-1))` by simp[] >>
     fs[me_slice_mem] >> decide_tac) >>
  `me_slice events after r = [(r,x)]` by
    (Cases_on `r` >> gvs[me_slice_def,me_row_def]) >>
  `me_slice events after through = me_slice events after r ++ me_slice events r through`
    by metis_tac[me_slice_split] >> pop_assum mp_tac >> simp[]
QED
