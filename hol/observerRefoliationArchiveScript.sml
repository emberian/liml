Theory observerRefoliationArchive
Ancestors observerRefoliation fiberEvidence list pair pred_set

(* At an adjacent checkpoint the resident remembers only the preceding
   support. An archive additionally retains paid observations from every
   earlier cut. Both schedules keep the original turn boundaries. *)
Definition ora_adjacent_def:
  ora_adjacent previous [] = [] /\
  ora_adjacent previous (s::ss) = oro_new previous s :: ora_adjacent s ss
End
Definition ora_held_def:
  ora_held held [] = [] /\
  ora_held held (s::ss) = oro_new held s :: ora_held (held UNION s) ss
End
Definition ora_seen_def:
  ora_seen [] = {} /\ ora_seen (s::ss) = s UNION ora_seen ss
End
Definition ora_end_def:
  ora_end x [] = x /\ ora_end x (s::ss) = ora_end s ss
End

(* New observations that die at the middle cut and old observations
   returning after an absence are exactly the excess of the adjacent
   two-step schedule over an endpoint-only audit. *)
Theorem ora_two_excess:
  (oro_new A B UNION oro_new B C) DIFF oro_new A C =
    (B DIFF (A UNION C)) UNION ((A INTER C) DIFF B)
Proof simp[oro_new_def] >> SET_TAC[]
QED

Theorem ora_two_compose_iff:
  oro_new A B UNION oro_new B C = oro_new A C <=>
  B SUBSET A UNION C /\ A INTER C SUBSET B
Proof simp[oro_new_def] >> SET_TAC[]
QED

Theorem ora_endpoint_from_archive:
  oro_new A C = (oro_new A B INTER C) UNION oro_new (A UNION B) C
Proof simp[oro_new_def] >> SET_TAC[]
QED

Theorem ora_held_append:
  !first held. ora_held held (first ++ rest) =
    ora_held held first ++ ora_held (held UNION ora_seen first) rest
Proof Induct >> simp[ora_held_def,ora_seen_def,UNION_ASSOC]
QED

Theorem ora_held_total:
  !cuts held. ora_seen (ora_held held cuts) = oro_new held (ora_seen cuts)
Proof Induct >> simp[ora_seen_def,ora_held_def,oro_new_def] >> SET_TAC[]
QED

Theorem ora_held_at:
  !prefix held. EL (LENGTH prefix) (ora_held held (prefix ++ now::later)) =
                oro_new (held UNION ora_seen prefix) now
Proof Induct >> simp[ora_held_def,ora_seen_def,UNION_ASSOC]
QED

Theorem ora_adjacent_at:
  !prefix previous. EL (LENGTH prefix) (ora_adjacent previous (prefix ++ now::later)) =
                    oro_new (ora_end previous prefix) now
Proof Induct >> simp[ora_adjacent_def,ora_end_def]
QED

Definition ora_contiguous_def:
  (ora_contiguous held previous [] <=> T) /\
  (ora_contiguous held previous (s::ss) <=>
    s INTER held SUBSET previous /\ ora_contiguous (held UNION s) s ss)
End

(* For every prefix, a previously seen reading which is offered again
   must have survived the immediately preceding cut. This characterizes
   equality of schedules, including the turns on which requests appear. *)
Theorem ora_same_schedule:
  !cuts held previous. previous SUBSET held ==>
    (ora_adjacent previous cuts = ora_held held cuts <=> ora_contiguous held previous cuts)
Proof
  Induct >- simp[ora_adjacent_def,ora_held_def,ora_contiguous_def] >>
  rpt gen_tac >> strip_tac >>
  `h SUBSET held UNION h` by SET_TAC[] >>
  `ora_adjacent h cuts = ora_held (held UNION h) cuts <=> ora_contiguous (held UNION h) h cuts`
    by metis_tac[] >>
  simp[ora_adjacent_def,ora_held_def,ora_contiguous_def,oro_new_def,
       SET_RULE ``p SUBSET a ==> (h DIFF p = h DIFF a <=> h INTER a SUBSET p)``]
QED

Theorem ora_end_seen:
  !cuts previous. ora_end previous cuts SUBSET previous UNION ora_seen cuts
Proof
  Induct >- simp[ora_end_def,ora_seen_def] >>
  rpt gen_tac >> first_x_assum (qspec_then `h` mp_tac) >>
  simp[ora_end_def,ora_seen_def,SUBSET_DEF] >> metis_tac[]
QED

Theorem ora_direct_final:
  ora_seen (ora_held A cuts) INTER ora_end A cuts = oro_new A (ora_end A cuts)
Proof simp[ora_held_total,oro_new_def] >> mp_tac (Q.SPECL [`cuts`,`A`] ora_end_seen) >> SET_TAC[]
QED

(* Every newly required reading is paid at most once on the archive-backed
   schedule. Port-level receipts can still distinguish different uses. *)
Theorem ora_no_double_charge:
  !cuts held. LENGTH (FILTER (λstage. z IN stage) (ora_held held cuts)) =
    if z IN ora_seen cuts /\ z NOTIN held then 1 else 0
Proof
  Induct >> simp[ora_seen_def,ora_held_def,oro_new_def] >>
  rpt gen_tac >> Cases_on `z IN h` >> Cases_on `z IN held` >> simp[]
QED

(* A visible fact can have returned while its original evidence has lost
   authority. Split the work into new readouts and old readouts for which
   no archived proof currently checks. *)
Theorem ora_revalidation:
  oro_new (held INTER {z | has_support accepts certificates z}) target =
  oro_new held target UNION residual accepts certificates (held INTER target) /\
  DISJOINT (oro_new held target) (residual accepts certificates (held INTER target))
Proof
  simp[oro_new_def,residual_def,EXTENSION,DISJOINT_ALT] >> metis_tac[]
QED
