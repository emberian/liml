Theory scopedObservationMethods
Ancestors scopedObservationImage scopedObservationCandle scopedObservationTable observationLift
          finiteObservationOrder scopedOperationProgram list option pair arithmetic

(* The component's ordinal is part of the origin word recorded by bind in
   environment_observation.py. List methods consume an index, while lift
   and pull consume a source position and a destination choice. *)
Datatype:
  som_selector = SomBefore | SomAfter | SomBeforeAlternative | SomAfterAlternative
               | SomShared | SomAdded | SomLost
End
Datatype:
  som_component = SomList som_selector | SomLift | SomPull
End
Datatype:
  som_arg = SomIndex num | SomChoice num num
End

Definition som_components_def:
  som_components = [SomList SomBefore; SomList SomAfter;
    SomList SomBeforeAlternative; SomList SomAfterAlternative;
    SomList SomShared; SomList SomAdded; SomList SomLost; SomLift; SomPull]
End

Definition som_index_def:
  som_index method = THE (INDEX_OF method som_components)
End

Theorem som_component_index:
  oEL (som_index method) som_components = SOME method
Proof
  Cases_on `method` >> TRY (rename1 `SomList s` >> Cases_on `s`) >>
  EVAL_TAC
QED

Theorem som_component_at:
  oEL slot som_components = SOME method <=> slot = som_index method
Proof
  reverse eq_tac >- simp[som_component_index] >>
  rw[oEL_EQ_EL,som_index_def] >>
  `ALL_DISTINCT som_components` by EVAL_TAC >>
  simp[ALL_DISTINCT_INDEX_OF_EL]
QED

Definition som_signature_def:
  som_signature (SomList s) = (SONat,SOPair SOBool SONat) /\
  som_signature SomLift = (SOPair SONat SONat,SOPair SOBool SONat) /\
  som_signature SomPull = (SOPair SONat SONat,SOPair SOBool SONat)
End

Definition som_arg_type_def:
  som_arg_type (SomIndex i) = SONat /\
  som_arg_type (SomChoice i k) = SOPair SONat SONat
End

Definition som_wire_def:
  som_wire NONE = (F,0:num) /\ som_wire (SOME n) = (T,n)
End

Theorem som_wire_exact[simp]:
  (som_wire result = (T,n) <=> result = SOME n) /\
  (som_wire result = (F,n) <=> result = NONE /\ n = 0)
Proof Cases_on `result` >> simp[som_wire_def] >> metis_tac[]
QED

(* The before/after methods preserve every table occurrence. The certificate
   already supplies the ordered residues, while shared is computed from both
   tables on demand. *)
Definition som_rows_def:
  som_rows (left:(num # num) list) (right:(num # num) list) (added:num list) (lost:num list) s =
    case s of
      SomBefore => MAP SND left | SomAfter => MAP SND right
    | SomBeforeAlternative => MAP FST left | SomAfterAlternative => MAP FST right
    | SomShared => soi_shared left right | SomAdded => added | SomLost => lost
End

Definition som_at_def:
  som_at left right added lost s i = som_wire (oEL i (som_rows left right added lost s))
End

Theorem som_at_exact:
  (som_at left right added lost s i = (T,v) <=>
     i < LENGTH (som_rows left right added lost s) /\ v = EL i (som_rows left right added lost s)) /\
  (som_at left right added lost s i = (F,0) <=> LENGTH (som_rows left right added lost s) <= i)
Proof simp[som_at_def,oEL_EQ_EL,oEL_THM] >> rw[] >> simp[]
QED

Triviality som_at_mem:
  (?i. som_at left right added lost s i = (T,v)) <=> MEM v (som_rows left right added lost s)
Proof simp[som_at_exact,MEM_EL] >> metis_tac[]
QED

Triviality som_table_columns:
  soi_table f xs = SOME rows ==>
    ((oEL i (MAP FST rows) = SOME a <=> i < LENGTH xs /\ a = EL i xs) /\
     (oEL i (MAP SND rows) = SOME v <=> i < LENGTH xs /\ f i (EL i xs) = SOME v))
Proof
  simp[soi_table_at,oEL_EQ_EL] >> strip_tac >> Cases_on `i < LENGTH xs` >>
  fs[EL_MAP] >> metis_tac[EL_MAP,SOME_11]
QED

Theorem som_verified_rows:
  soi_compare f xs g ys = SOME (left,right,added,lost) ==>
    ((som_at left right added lost SomBeforeAlternative i = (T,a) <=>
        i < LENGTH xs /\ a = EL i xs) /\
     (som_at left right added lost SomBefore i = (T,v) <=>
        i < LENGTH xs /\ f i (EL i xs) = SOME v) /\
     (som_at left right added lost SomAfterAlternative j = (T,b) <=>
        j < LENGTH ys /\ b = EL j ys) /\
     (som_at left right added lost SomAfter j = (T,w) <=>
        j < LENGTH ys /\ g j (EL j ys) = SOME w))
Proof simp[soi_compare_exact,som_at_def,som_rows_def] >> metis_tac[som_table_columns]
QED

Theorem som_verified_classes:
  soi_compare f xs g ys = SOME (left,right,added,lost) ==>
    let old = (?i. i < LENGTH xs /\ f i (EL i xs) = SOME v);
        new = (?j. j < LENGTH ys /\ g j (EL j ys) = SOME v) in
    ((?i. som_at left right added lost SomShared i = (T,v)) <=> old /\ new) /\
    ((?i. som_at left right added lost SomAdded i = (T,v)) <=> ~old /\ new) /\
    ((?i. som_at left right added lost SomLost i = (T,v)) <=> old /\ ~new)
Proof
  simp[soi_compare_exact] >> strip_tac >> gvs[] >>
  simp[som_at_mem,som_rows_def,soi_shared_def,soi_unseen_def,MEM_FILTER] >>
  metis_tac[soi_table_mem]
QED

(* All three class selectors rank a qualifying first occurrence by the
   number of distinct qualifying readings that precede it. *)
Theorem som_first_rank:
  P v /\ ~MEM v prefix ==>
  oEL (LENGTH (foo_first (FILTER P prefix)))
      (foo_first (FILTER P (prefix ++ v::suffix))) = SOME v
Proof
  strip_tac >>
  simp[FILTER_APPEND_DISTRIB,foo_first_append,foo_first_cons,MEM_FILTER,oEL_THM,EL_APPEND_EQN]
QED

Theorem som_verified_order:
  soi_compare f xs g ys = SOME (left,right,added,lost) ==>
  som_rows left right added lost SomShared =
     foo_first (FILTER (λv. MEM v (MAP SND left)) (MAP SND right)) /\
  som_rows left right added lost SomAdded =
     foo_first (FILTER (λv. ~MEM v (MAP SND left)) (MAP SND right)) /\
  som_rows left right added lost SomLost =
     foo_first (FILTER (λv. ~MEM v (MAP SND right)) (MAP SND left))
Proof simp[soi_compare_exact,som_rows_def,soi_shared_def,soi_unseen_def]
QED

Theorem som_verified_first:
  soi_compare f xs g ys = SOME (l,r,a,b) /\ ~MEM v prefix ==>
  (MAP SND r = prefix ++ v::suffix ==>
    let held = λw. MEM w (MAP SND l) in
    if held v then som_at l r a b SomShared (LENGTH (foo_first (FILTER held prefix))) = (T,v)
    else som_at l r a b SomAdded (LENGTH (foo_first (FILTER (λw. ~held w) prefix))) = (T,v)) /\
  (MAP SND l = prefix ++ v::suffix /\ ~MEM v (MAP SND r) ==>
    som_at l r a b SomLost (LENGTH (foo_first (FILTER (λw. ~MEM w (MAP SND r)) prefix))) = (T,v))
Proof
  strip_tac >> drule som_verified_order >> strip_tac >>
  rw[som_at_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC,APPEND] >>
  irule som_first_rank >> simp[]
QED

Theorem som_verified_class_index_unique:
  soi_compare f xs g ys = SOME (left,right,added,lost) /\
  MEM s [SomShared;SomAdded;SomLost] /\
  som_at left right added lost s i = (T,v) /\ som_at left right added lost s j = (T,v) ==>
  i = j
Proof
  strip_tac >>
  `ALL_DISTINCT (som_rows left right added lost s)`
    by (drule som_verified_order >> fs[] >> metis_tac[foo_first_distinct]) >>
  fs[som_at_exact] >> metis_tac[ALL_DISTINCT_EL_IMP]
QED

(* The outer option records a signature mismatch. A well-typed call always
   returns the host's boolean/natural pair, including at the end of a list
   or of a choice of correspondences. *)
Definition som_value_def:
  som_value left right added lost (SomList s) (SomIndex i) =
    SOME (som_at left right added lost s i) /\
  som_value left right added lost SomLift (SomChoice i k) =
    SOME (som_wire (sot_lift left right i k)) /\
  som_value left right added lost SomPull (SomChoice i k) =
    SOME (som_wire (sot_lift right left i k)) /\
  som_value left right added lost (SomList s) (SomChoice i k) = NONE /\
  som_value left right added lost SomLift (SomIndex i) = NONE /\
  som_value left right added lost SomPull (SomIndex i) = NONE
End

Theorem som_value_signature:
  (IS_SOME (som_value left right added lost method arg) <=>
     som_arg_type arg = FST (som_signature method)) /\
  (som_value left right added lost method arg = SOME (F,n) ==> n = 0)
Proof
  Cases_on `method` >> Cases_on `arg` >>
  simp[som_signature_def,som_arg_type_def,som_value_def,som_at_def]
QED

Theorem som_choices_exact:
  (som_value l r a b SomLift (SomChoice i k) = SOME (T,j) <=>
   i < LENGTH l /\ j < LENGTH r /\ SND (EL j r) = SND (EL i l) /\
   k = LENGTH (FILTER (λrow. SND row = SND (EL i l)) (TAKE j r))) /\
  (som_value l r a b SomPull (SomChoice i k) = SOME (T,j) <=>
   i < LENGTH r /\ j < LENGTH l /\ SND (EL j l) = SND (EL i r) /\
   k = LENGTH (FILTER (λrow. SND row = SND (EL i r)) (TAKE j l)))
Proof simp[som_value_def,sot_lift_exact]
QED

Theorem som_choices_end:
  (som_value l r a b SomLift (SomChoice i k) = SOME (F,0) <=>
   LENGTH l <= i \/ LENGTH (FILTER (λrow. SND row = SND (EL i l)) r) <= k) /\
  (som_value l r a b SomPull (SomChoice i k) = SOME (F,0) <=>
   LENGTH r <= i \/ LENGTH (FILTER (λrow. SND row = SND (EL i r)) l) <= k)
Proof
  simp[som_value_def] >>
  pure_rewrite_tac[GSYM NOT_IS_SOME_EQ_NONE,sot_lift_some] >> decide_tac
QED

Theorem som_verified_choices:
  soi_compare f xs g ys = SOME (l,r,a,b) ==>
    (som_value l r a b SomLift (SomChoice i k) = SOME (T,j) ==>
     som_value l r a b (SomList SomAfterAlternative) (SomIndex j) = SOME (T,EL j ys) /\
     ?v. f i (EL i xs) = SOME v /\ g j (EL j ys) = SOME v) /\
    (som_value l r a b SomPull (SomChoice i k) = SOME (T,j) ==>
     som_value l r a b (SomList SomBeforeAlternative) (SomIndex j) = SOME (T,EL j xs) /\
     ?v. g i (EL i ys) = SOME v /\ f j (EL j xs) = SOME v)
Proof
  simp[soi_compare_exact,som_value_def,som_at_def,som_rows_def] >>
  strip_tac >> conj_tac >> strip_tac >> drule_all sot_selected_readers >> simp[]
QED

(* At the mathematical handoff, a failed table replay or unrecognized slot
   has no answer. The host separately opens the seal and rechecks the proof
   before offering any of these methods. *)
Definition som_dispatch_def:
  som_dispatch f xs g ys slot arg =
    OPTION_BIND (oEL slot som_components) (λmethod.
      OPTION_BIND (soi_compare f xs g ys) (λ(l,r,a,b). som_value l r a b method arg))
End

Theorem som_dispatch_exact:
  som_dispatch f xs g ys slot arg = SOME answer <=>
    ?method l r a b. slot = som_index method /\
    soi_compare f xs g ys = SOME (l,r,a,b) /\ som_value l r a b method arg = SOME answer
Proof simp[som_dispatch_def,OPTION_BIND_SOME,EXISTS_PROD,som_component_at] >> metis_tac[]
QED
