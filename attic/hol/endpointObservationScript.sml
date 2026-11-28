Theory endpointObservation
Ancestors endpointCustody arithmetic list option pred_set

(* Reads cite an epoch. They can overlap other reads, including reads of a
   terminal head. A consuming turn still checks the session, holder and epoch. *)
Datatype:
  eo_item = EOPeek num num | EOConsume ('i ec_turn)
End

Definition eo_key_def[simp]:
  eo_key (EOPeek k n) = k /\ eo_key (EOConsume t) = t.ec_endpoint
End

Definition eo_step_def[simp]:
  eo_step live delta (EOPeek k n) b = (if ec_stamp b k = n then SOME b else NONE) /\
  eo_step live delta (EOConsume t) b = ec_step live delta t b
End

Definition eo_run_def:
  eo_run live delta [] b = SOME b /\
  eo_run live delta (h::ts) b =
    case eo_step live delta h b of NONE => NONE | SOME c => eo_run live delta ts c
End

Definition eo_consumes_def[simp]:
  eo_consumes [] = [] /\
  eo_consumes (EOPeek k n::ts) = eo_consumes ts /\
  eo_consumes (EOConsume t::ts) = t::eo_consumes ts
End

Definition eo_writes_def:
  eo_writes ts = ec_footprint (eo_consumes ts)
End

Definition eo_access_def:
  eo_access ts = set (MAP eo_key ts)
End

Theorem eo_writes_cons[simp]:
  eo_writes [] = {} /\
  eo_writes (EOPeek k n::ts) = eo_writes ts /\
  eo_writes (EOConsume t::ts) = t.ec_endpoint INSERT eo_writes ts
Proof simp[eo_writes_def]
QED

Theorem eo_access_cons[simp]:
  eo_access [] = {} /\ eo_access (h::ts) = eo_key h INSERT eo_access ts
Proof simp[eo_access_def]
QED

Theorem eo_access_append[simp]:
  eo_access (xs ++ ys) = eo_access xs UNION eo_access ys
Proof simp[eo_access_def]
QED

Theorem eo_writes_append[simp]:
  !xs. eo_writes (xs ++ ys) = eo_writes xs UNION eo_writes ys
Proof Induct >- simp[] >> Cases_on `h` >> fs[EXTENSION] >> metis_tac[]
QED

Theorem eo_run_cons:
  eo_run live delta (h::ts) b = SOME a <=>
  ?c. eo_step live delta h b = SOME c /\ eo_run live delta ts c = SOME a
Proof Cases_on `eo_step live delta h b` >> simp[eo_run_def]
QED

Theorem eo_run_append:
  !xs b. eo_run live delta (xs ++ ys) b = SOME a <=>
         ?c. eo_run live delta xs b = SOME c /\ eo_run live delta ys c = SOME a
Proof Induct >- simp[eo_run_def] >> simp[eo_run_cons] >> metis_tac[]
QED

Theorem eo_run_consumes:
  !ts b a. eo_run live delta ts b = SOME a ==> ec_run live delta (eo_consumes ts) b = SOME a
Proof
  Induct >- simp[eo_run_def,ec_run_def] >>
  Cases_on `h` >> simp[eo_run_cons,ec_run_cons] >>
  rpt gen_tac >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED

Theorem eo_stamp_trace:
  eo_run live delta ts b = SOME a ==>
  ec_stamp a k = ec_stamp b k + LENGTH (FILTER (λt. t.ec_endpoint = k) (eo_consumes ts))
Proof metis_tac[eo_run_consumes,ec_stamp_trace]
QED

Theorem eo_epoch_unchanged:
  eo_run live delta ts b = SOME a ==>
  (ec_stamp a k = ec_stamp b k <=> k NOTIN eo_writes ts)
Proof simp[eo_writes_def] >> metis_tac[eo_run_consumes,ec_epoch_unchanged]
QED

Theorem eo_untouched:
  eo_run live delta ts b = SOME a /\ k NOTIN eo_writes ts ==> a k = b k
Proof simp[eo_writes_def] >> metis_tac[eo_run_consumes,ec_untouched]
QED

(* The first observation or spend fixes the starting epoch even when a later
   operation in the same log uses a new, privately computed epoch. *)
Theorem eo_first_epoch:
  !ts b a c d. eo_run live delta ts b = SOME a /\ eo_run live delta ts c = SOME d /\
               k IN eo_access ts ==> ec_stamp b k = ec_stamp c k
Proof
  Induct >- simp[] >> Cases_on `h`
  >- (simp[eo_run_cons] >> rpt gen_tac >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]) >>
  simp[eo_run_cons] >> rpt gen_tac >> strip_tac >>
  Cases_on `k = e.ec_endpoint` >> gvs[] >> metis_tac[ec_step_epoch,ADD_0]
QED

Triviality eo_step_frame:
  eo_step live delta h b = SOME a /\ eo_key h IN P ==>
  eo_step live delta h (ec_overlay P b frame) = SOME (ec_overlay P a frame)
Proof
  Cases_on `h`
  >- (simp[ec_overlay_def,ec_stamp_def] >> metis_tac[]) >>
  simp[] >> strip_tac >>
  `ec_run live delta [e] b = SOME a` by simp[ec_run_def] >>
  `ec_footprint [e] SUBSET P` by simp[] >>
  drule_all ec_trace_frame >> disch_then (qspec_then `frame` mp_tac) >>
  simp[ec_run_cons,ec_run_def]
QED

Theorem eo_trace_frame:
  !ts b a. eo_run live delta ts b = SOME a /\ eo_access ts SUBSET P ==>
    eo_run live delta ts (ec_overlay P b frame) = SOME (ec_overlay P a frame)
Proof Induct >- simp[eo_run_def] >> simp[eo_run_cons] >> metis_tac[eo_step_frame]
QED

Theorem eo_serial_requires:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  eo_run live delta ys left = SOME final ==> DISJOINT (eo_writes xs) (eo_access ys)
Proof rw[IN_DISJOINT] >> metis_tac[eo_first_epoch,eo_epoch_unchanged]
QED

Theorem eo_serial_overlay:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  DISJOINT (eo_writes xs) (eo_access ys) ==>
  eo_run live delta ys left = SOME (ec_overlay (eo_access ys) right left)
Proof
  strip_tac >>
  `ec_overlay (eo_access ys) b left = left` by
    (rw[FUN_EQ_THM,ec_overlay_def] >> fs[IN_DISJOINT] >> metis_tac[eo_untouched]) >>
  metis_tac[eo_trace_frame,SUBSET_REFL]
QED

Theorem eo_write_subset:
  !ts. eo_writes ts SUBSET eo_access ts
Proof Induct >> simp[] >> Cases_on `h` >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem eo_disjoint_join:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  DISJOINT (eo_writes xs) (eo_access ys) /\ DISJOINT (eo_writes ys) (eo_access xs) ==>
  let final = ec_overlay (eo_access ys) right left in
    eo_run live delta (xs ++ ys) b = SOME final /\ eo_run live delta (ys ++ xs) b = SOME final
Proof
  simp[LET_THM,eo_run_append] >> strip_tac >>
  `ec_overlay (eo_access xs) left right = ec_overlay (eo_access ys) right left` by
    (rw[FUN_EQ_THM,ec_overlay_def] >> fs[IN_DISJOINT] >>
     metis_tac[eo_untouched,eo_write_subset,SUBSET_DEF]) >>
  metis_tac[eo_serial_overlay]
QED

Theorem eo_serialization_exact:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right ==>
  ((?final. eo_run live delta (xs ++ ys) b = SOME final) <=>
     DISJOINT (eo_writes xs) (eo_access ys)) /\
  ((?final. eo_run live delta (xs ++ ys) b = SOME final /\ eo_run live delta (ys ++ xs) b = SOME final) <=>
     DISJOINT (eo_writes xs) (eo_access ys) /\ DISJOINT (eo_writes ys) (eo_access xs))
Proof
  strip_tac >>
  metis_tac[eo_run_append,eo_serial_requires,eo_serial_overlay,
            SIMP_RULE (srw_ss()) [LET_THM] eo_disjoint_join,optionTheory.SOME_11]
QED

Theorem eo_shared_peek:
  ec_stamp b k = n ==>
  eo_run live delta [EOPeek k n; EOPeek k n] b = SOME b
Proof simp[eo_run_def]
QED

(* Partial intermediate boards never escape a failed committed transaction. *)
Definition eo_commit_def:
  eo_commit live delta ts b =
    case eo_run live delta ts b of NONE => (F,b) | SOME final => (T,final)
End

Theorem eo_run_sequential:
  !xs b. eo_run live delta (xs ++ ys) b =
    case eo_run live delta xs b of NONE => NONE | SOME c => eo_run live delta ys c
Proof
  Induct >- simp[eo_run_def] >> gen_tac >> gen_tac >>
  Cases_on `eo_step live delta h b` >> simp[eo_run_def]
QED

Theorem eo_atomic_append:
  eo_commit live delta (xs ++ ys) b =
    case eo_run live delta xs b of NONE => (F,b) | SOME c =>
      case eo_run live delta ys c of NONE => (F,b) | SOME final => (T,final)
Proof simp[eo_commit_def,eo_run_sequential] >> Cases_on `eo_run live delta xs b` >> simp[]
QED

Theorem eo_two_successful_orders_agree:
  eo_run live delta xs b = SOME left /\ eo_run live delta ys b = SOME right /\
  eo_run live delta (xs ++ ys) b = SOME lr /\ eo_run live delta (ys ++ xs) b = SOME rl ==>
  lr = rl
Proof
  strip_tac >>
  `DISJOINT (eo_writes xs) (eo_access ys) /\ DISJOINT (eo_writes ys) (eo_access xs)`
    by metis_tac[eo_run_append,eo_serial_requires,optionTheory.SOME_11] >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] eo_disjoint_join,optionTheory.SOME_11]
QED

Theorem eo_read_only_board:
  eo_run live delta rs b = SOME c /\ eo_writes rs = {} ==> c = b
Proof
  strip_tac >> irule EQ_EXT >> qx_gen_tac `k` >>
  `k NOTIN eo_writes rs` by fs[] >> metis_tac[eo_untouched]
QED

Theorem eo_readers_share:
  eo_run live delta rs b = SOME left /\ eo_run live delta ss b = SOME right /\
  eo_writes rs = {} /\ eo_writes ss = {} ==>
  eo_run live delta (rs ++ ss) b = SOME b /\ eo_run live delta (ss ++ rs) b = SOME b
Proof rw[eo_run_append] >> metis_tac[eo_read_only_board]
QED
