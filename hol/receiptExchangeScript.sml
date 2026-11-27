Theory receiptExchange
Ancestors
  commonWitness regraftGuard receiptPosition list pair option arithmetic

(* A replayed leaf supplies both the event-specific alternatives and the
   membership indices used by Candle. replay is the custodian's verdict on
   this exact issued job. Every state-dependent guard reads this object's
   current version or a declared dependency. Grant and cut are frozen during
   the exchange; editing either requires treating it as a shared resource. *)
Datatype:
  bx_job = <| issuing_world : num; writer : num; object_key : num;
              grant_epoch : num; expected_version : num; ticket : num;
              observations : (num # num) list; scope : num list;
              cases : (num # num list) list; candidate : num;
              selections : num list; proof_id : num |>
End

Definition bx_picks_def:
  bx_picks job = LIST_REL
    (λrow i. i < LENGTH (SND row) ∧ EL i (SND row) = job.candidate)
    job.cases job.selections
End

Definition bx_claim_def:
  bx_claim replay current job <=>
    replay job ∧ bx_picks job ∧ SND (current job) = job.cases ∧
    common_decision (FST (current job)) job.scope (SND (current job)) job.candidate = 0
End

Definition bx_enabled_def:
  bx_enabled replay scopes grants (store:num -> num # num) job <=>
    EVERY (λkv. SND (store (FST kv)) = SND kv) job.observations ∧
    regraft_decision [job.issuing_world; job.writer; job.object_key; job.grant_epoch]
      (FST (grants job.object_key)) job.expected_version (FST (store job.object_key))
      (SND (grants job.object_key)) (bx_claim replay scopes job) = 0
End

Definition bx_store_def:
  bx_store job (store:num -> num # num) k =
    if k = job.object_key then (SUC (FST (store k)),job.candidate) else store k
End

(* The return records each observed location/version/value as well as the
   pre-write version/value and the original proof ticket. *)
Definition bx_receipt_def:
  bx_receipt (store:num -> num # num) job =
    (job,store job.object_key,MAP (λkv. (FST kv,store (FST kv))) job.observations)
End

Definition bx_footprint_def:
  bx_footprint job = job.object_key::MAP FST job.observations
End

Definition bx_independent_def:
  bx_independent a b <=>
    ~MEM a.object_key (bx_footprint b) ∧ ~MEM b.object_key (bx_footprint a)
End

Definition bx_run_def:
  bx_run replay scopes grants store [] = SOME (store,[]) ∧
  bx_run replay scopes grants store (job::rest) =
    if bx_enabled replay scopes grants store job then
      OPTION_MAP (λ(result,rs). (result,bx_receipt store job::rs))
                 (bx_run replay scopes grants (bx_store job store) rest)
    else NONE
End

Theorem bx_checked_grounds:
  bx_claim replay scopes job ==>
    replay job ∧ FST (scopes job) = job.scope ∧ SND (scopes job) = job.cases ∧
    job.cases <> [] ∧
    common_value job.cases job.candidate ∧ bx_picks job
Proof
  simp[bx_claim_def,common_decision_def] >> rw[] >> gvs[]
QED

Theorem bx_independent_symmetric:
  bx_independent a b <=> bx_independent b a
Proof
  simp[bx_independent_def,CONJ_COMM]
QED

Theorem bx_unread_write:
  ~MEM a.object_key (bx_footprint b) ==>
  bx_store a s b.object_key = s b.object_key ∧
  (!kv. MEM kv b.observations ==> bx_store a s (FST kv) = s (FST kv))
Proof
  simp[bx_footprint_def,MEM_MAP,bx_store_def] >> metis_tac[]
QED

Theorem bx_read_stable:
  ~MEM a.object_key (bx_footprint b) ==>
  bx_enabled r c g (bx_store a s) b = bx_enabled r c g s b
Proof
  strip_tac >> drule bx_unread_write >> simp[bx_enabled_def,EVERY_MEM] >>
  metis_tac[]
QED

Theorem bx_receipt_stable:
  ~MEM a.object_key (bx_footprint b) ==>
  bx_receipt (bx_store a s) b = bx_receipt s b
Proof
  strip_tac >> drule bx_unread_write >> simp[bx_receipt_def,MAP_EQ_f] >>
  metis_tac[]
QED

Theorem bx_writes_commute:
  bx_independent a b ==> bx_store b (bx_store a s) = bx_store a (bx_store b s)
Proof
  simp[bx_independent_def,bx_footprint_def,FUN_EQ_THM,bx_store_def] >>
  rw[] >> Cases_on `x = a.object_key` >> Cases_on `x = b.object_key` >> gvs[]
QED

Theorem bx_exchange_square:
  bx_independent a b ==>
  ((bx_enabled r c g s a ∧ bx_enabled r c g (bx_store a s) b) <=>
   (bx_enabled r c g s b ∧ bx_enabled r c g (bx_store b s) a)) ∧
  bx_store b (bx_store a s) = bx_store a (bx_store b s) ∧
  bx_receipt (bx_store a s) b = bx_receipt s b ∧
  bx_receipt (bx_store b s) a = bx_receipt s a
Proof
  strip_tac >> drule bx_writes_commute >> fs[bx_independent_def] >>
  metis_tac[bx_read_stable,bx_receipt_stable]
QED

Theorem bx_cons_success:
  bx_run r c g s (a::as') = SOME (t,a'::rs) <=>
  bx_enabled r c g s a ∧ a' = bx_receipt s a ∧
  bx_run r c g (bx_store a s) as' = SOME (t,rs)
Proof
  simp[bx_run_def] >> rw[] >>
  Cases_on `bx_run r c g (bx_store a s) as'` >> gvs[] >>
  PairCases_on `x` >> simp[] >> metis_tac[]
QED

Theorem bx_exchange_with_continuation:
  bx_independent a b ∧
  bx_run r c g s (a::b::rest) = SOME (dest,ra::rb::rs) ==>
  bx_run r c g s (b::a::rest) = SOME (dest,rb::ra::rs)
Proof
  simp[bx_cons_success] >> metis_tac[bx_exchange_square]
QED

Theorem bx_exchange_under_first_binder:
  bx_independent b d ∧
  bx_run r c g s (a::b::d::rest) = SOME (dest,ra::rb::rd::rs) ==>
  bx_run r c g s (a::d::b::rest) = SOME (dest,ra::rd::rb::rs)
Proof
  strip_tac >>
  qpat_x_assum `bx_run _ _ _ _ (a::_) = _`
    (strip_assume_tac o MATCH_MP (iffLR bx_cons_success)) >>
  irule (iffRL bx_cons_success) >> asm_rewrite_tac[] >>
  irule bx_exchange_with_continuation >> simp[]
QED

(* Each side names all three legal intermediate squares of the hexagon.
   The unchanged suffix can include dependent guard checks/other writes. *)
Theorem bx_receipt_hexagon:
  bx_independent a b ∧ bx_independent a d ∧ bx_independent b d ∧
  bx_run r c g s (a::b::d::tail) = SOME (dest,ra::rb::rd::rs) ==>
  bx_run r c g s (b::a::d::tail) = SOME (dest,rb::ra::rd::rs) ∧
  bx_run r c g s (b::d::a::tail) = SOME (dest,rb::rd::ra::rs) ∧
  bx_run r c g s (a::d::b::tail) = SOME (dest,ra::rd::rb::rs) ∧
  bx_run r c g s (d::a::b::tail) = SOME (dest,rd::ra::rb::rs) ∧
  bx_run r c g s (d::b::a::tail) = SOME (dest,rd::rb::ra::rs)
Proof
  strip_tac >>
  `bx_run r c g s (b::a::d::tail) = SOME (dest,rb::ra::rd::rs)`
      by (irule bx_exchange_with_continuation >> simp[]) >>
  `bx_run r c g s (b::d::a::tail) = SOME (dest,rb::rd::ra::rs)`
      by (irule bx_exchange_under_first_binder >> simp[]) >>
  `bx_run r c g s (a::d::b::tail) = SOME (dest,ra::rd::rb::rs)`
      by (irule bx_exchange_under_first_binder >> simp[]) >>
  `bx_run r c g s (d::a::b::tail) = SOME (dest,rd::ra::rb::rs)`
      by (irule bx_exchange_with_continuation >> simp[]) >>
  asm_rewrite_tac[] >> irule bx_exchange_with_continuation >> simp[]
QED

Theorem bx_enabled_replayed:
  bx_enabled r c g s j ==> bx_claim r c j
Proof
  rw[bx_enabled_def] >> gvs[regraft_decision_def,AllCaseEqs()]
QED

Theorem bx_enabled_version:
  bx_enabled r c g s j ==> FST (s j.object_key) = j.expected_version
Proof
  rw[bx_enabled_def] >> gvs[regraft_decision_def,AllCaseEqs()]
QED

Definition bx_typed_receipt_def:
  bx_typed_receipt r c j (original,prior,reads) <=>
    original = j ∧ FST prior = j.expected_version ∧ bx_claim r c j ∧
    MAP FST reads = MAP FST j.observations ∧
    MAP (λkv. SND (SND kv)) reads = MAP SND j.observations
End

Theorem bx_emission_typed:
  bx_enabled r c g s j ==> bx_typed_receipt r c j (bx_receipt s j)
Proof
  strip_tac >> drule bx_enabled_version >> drule bx_enabled_replayed >>
  fs[bx_enabled_def,EVERY_MEM,bx_receipt_def,bx_typed_receipt_def,MAP_MAP_o,combinTheory.o_DEF,MAP_EQ_f]
QED

Theorem bx_run_typed:
  !jobs s final rs. bx_run r c g s jobs = SOME (final,rs) ==>
  LIST_REL (bx_typed_receipt r c) jobs rs
Proof
  Induct >- simp[bx_run_def] >>
  rpt gen_tac >> simp[Once bx_run_def] >>
  Cases_on `bx_enabled r c g s h` >> simp[] >>
  Cases_on `bx_run r c g (bx_store h s) jobs` >> simp[] >>
  PairCases_on `x` >> simp[] >> rw[] >> metis_tac[bx_emission_typed]
QED

Theorem bx_triple_fiber:
  2 < LENGTH xs ==>
  (bx_fiber R p (bx_swap 0 (bx_swap 1 (bx_swap 0 xs)))
                (bx_swap 0 (bx_swap 1 (bx_swap 0 ys)))
                (bx_cursor 0 (bx_cursor 1 (bx_cursor 0 i))) <=>
   bx_fiber R p xs ys i)
Proof
  strip_tac >> simp[bx_receipt_exchange]
QED

Theorem bx_both_routes_preserve_dependent_fiber:
  bx_independent a b ∧ bx_independent a d ∧ bx_independent b d ∧
  bx_run r c g s (a::b::d::tail) = SOME (dest,ra::rb::rd::rs) ==>
  bx_run r c g s (d::b::a::tail) = SOME (dest,rd::rb::ra::rs) ∧
  (bx_fiber (bx_typed_receipt r c) post (d::b::a::tail) (rd::rb::ra::rs)
       (bx_cursor 0 (bx_cursor 1 (bx_cursor 0 i))) <=>
   bx_fiber (bx_typed_receipt r c) post (a::b::d::tail) (ra::rb::rd::rs) i) ∧
  (bx_cursor 0 (bx_cursor 1 (bx_cursor 0 i)) =
   bx_cursor 1 (bx_cursor 0 (bx_cursor 1 i)))
Proof
  strip_tac >> conj_tac >- metis_tac[bx_receipt_hexagon] >>
  `bx_fiber (bx_typed_receipt r c) post
       (bx_swap 0 (bx_swap 1 (bx_swap 0 (a::b::d::tail))))
       (bx_swap 0 (bx_swap 1 (bx_swap 0 (ra::rb::rd::rs))))
       (bx_cursor 0 (bx_cursor 1 (bx_cursor 0 i))) <=>
       bx_fiber (bx_typed_receipt r c) post (a::b::d::tail) (ra::rb::rd::rs) i`
      by simp[bx_triple_fiber] >>
  fs[bx_braid,bx_cursor_braid]
QED

(* An exchange script indexes the schedule as it stands at that step. *)
Definition bx_ok_step_def:
  bx_ok_step n jobs <=>
     SUC n < LENGTH jobs ∧ bx_independent (EL n jobs) (EL (SUC n) jobs)
End

Definition bx_legal_def:
  bx_legal jobs [] = T ∧
  bx_legal jobs (n::ns) = (bx_ok_step n jobs ∧ bx_legal (bx_swap n jobs) ns)
End

Theorem bx_legal_bounded:
  !jobs. bx_legal jobs ns ==> bx_allowed (LENGTH jobs) ns
Proof
  Induct_on `ns` >> simp[bx_legal_def,bx_allowed_def,bx_ok_step_def] >>
  rw[] >> first_x_assum (qspec_then `bx_swap h jobs` mp_tac) >> simp[bx_allowed_def]
QED

Theorem bx_run_cons_receipts:
  bx_run r c g s (j::jobs) = SOME (t,rs) ==>
  ?head tail. rs = head::tail ∧ head = bx_receipt s j ∧
    bx_enabled r c g s j ∧ bx_run r c g (bx_store j s) jobs = SOME(t,tail)
Proof
  rw[bx_run_def] >> gvs[AllCaseEqs(),UNCURRY] >>
  Cases_on `bx_run r c g (bx_store j s) jobs` >> gvs[] >>
  PairCases_on `x` >> gvs[]
QED

Theorem bx_step_sound:
  !jobs s t rs. bx_ok_step n jobs ∧ bx_run r c g s jobs = SOME(t,rs) ==>
  bx_run r c g s (bx_swap n jobs) = SOME(t,bx_swap n rs)
Proof
  Induct_on `n`
  >- (Cases_on `jobs` >> simp[bx_ok_step_def] >>
      Cases_on `t` >> simp[bx_ok_step_def,bx_swap_def] >>
      rpt strip_tac >>
      drule bx_run_cons_receipts >> strip_tac >> gvs[] >>
      drule bx_run_cons_receipts >> strip_tac >> gvs[bx_swap_def] >>
      irule bx_exchange_with_continuation >> simp[bx_cons_success]) >>
  Cases_on `jobs` >> simp[bx_ok_step_def,bx_swap_def] >>
  rpt strip_tac >> drule bx_run_cons_receipts >> strip_tac >> gvs[bx_swap_def,bx_cons_success] >>
  first_x_assum irule >> simp[bx_ok_step_def]
QED

Theorem bx_reverse_step:
  bx_ok_step n jobs ==> bx_ok_step n (bx_swap n jobs)
Proof
  simp[bx_ok_step_def] >> rpt strip_tac >>
  `n < LENGTH jobs` by decide_tac >>
  `EL (bx_cursor n n) (bx_swap n jobs) = EL n jobs ∧
   EL (bx_cursor n (SUC n)) (bx_swap n jobs) = EL (SUC n) jobs`
      by metis_tac[bx_lookup] >>
  gvs[bx_cursor_def] >> metis_tac[bx_independent_symmetric]
QED

Theorem bx_step_exact:
  bx_ok_step n jobs ==>
  bx_run r c g s (bx_swap n jobs) =
    OPTION_MAP (λ(t,rs). (t,bx_swap n rs)) (bx_run r c g s jobs)
Proof
  strip_tac >> Cases_on `bx_run r c g s jobs` >> simp[]
  >- (Cases_on `bx_run r c g s (bx_swap n jobs)` >> simp[] >>
      PairCases_on `x` >>
      `bx_ok_step n (bx_swap n jobs)` by metis_tac[bx_reverse_step] >>
      drule_all bx_step_sound >> simp[]) >>
  PairCases_on `x` >> simp[] >> metis_tac[bx_step_sound]
QED

Theorem bx_route_exact:
  !jobs. bx_legal jobs ns ==>
  bx_run r c g s (bx_reorder ns jobs) =
    OPTION_MAP (λ(t,rs). (t,bx_reorder ns rs)) (bx_run r c g s jobs)
Proof
  Induct_on `ns`
  >- (simp[bx_reorder_def] >> gen_tac >>
      Cases_on `bx_run r c g s jobs` >> simp[] >> PairCases_on `x` >> simp[]) >>
  rw[bx_legal_def,bx_reorder_def] >>
  first_x_assum (qspec_then `bx_swap h jobs` mp_tac) >>
  simp[bx_step_exact] >>
  Cases_on `bx_run r c g s jobs` >> simp[] >> PairCases_on `x` >> simp[]
QED

Theorem bx_legal_route_sound:
  !jobs s t rs. bx_legal jobs ns ∧ bx_run r c g s jobs = SOME(t,rs) ==>
  bx_run r c g s (bx_reorder ns jobs) = SOME(t,bx_reorder ns rs)
Proof
  Induct_on `ns` >> simp[bx_legal_def,bx_reorder_def] >>
  metis_tac[bx_step_sound]
QED

(* Comparing the positional normal forms is complete for actions observable
   on arbitrary row labels. A fixed observer can identify more routes. *)
Theorem bx_normal_routes_on_admitted_runs:
  bx_legal jobs p ∧ bx_legal jobs q ∧ bx_run r c g s jobs = SOME(t,rs) ∧
  bx_normal (LENGTH jobs) p = bx_normal (LENGTH jobs) q ==>
    bx_run r c g s (bx_reorder p jobs) = SOME(t,bx_reorder q rs) ∧
    (!i. i < LENGTH jobs ==> bx_forward p i = bx_forward q i) ∧
    (!i. bx_fiber (bx_typed_receipt r c) post jobs rs i <=>
         bx_fiber (bx_typed_receipt r c) post (bx_reorder q jobs)
                    (bx_reorder q rs) (bx_forward q i))
Proof
  strip_tac >>
  `LENGTH jobs = LENGTH rs` by metis_tac[bx_run_typed,LIST_REL_LENGTH] >>
  `bx_allowed (LENGTH jobs) p ∧ bx_allowed (LENGTH jobs) q`
    by metis_tac[bx_legal_bounded] >>
  metis_tac[bx_legal_route_sound,bx_coherent_word_action,bx_route_fiber]
QED

(* Distinct proof tickets may attest the very same candidate. A continuation
   addressing the untransported first position can still tell the runs apart. *)
Definition bx_sample_def:
  bx_sample k w seen =
    <| issuing_world := 1; writer := 2; object_key := k; grant_epoch := 6;
       expected_version := 0; ticket := k+20; observations := seen;
       scope := [9;k]; cases := [(k,[w;w+10])]; candidate := w;
       selections := [0]; proof_id := 80+k |>
End

Definition bx_empty_def:
  bx_empty = (λk:num. (0n,0n))
End

Definition bx_live_def:
  bx_live k = ([1;2;k;6],T)
End

(* The same witness remains available in the enlarged family, at a different
   membership position in its new row. The prior claim is scoped to the old
   table. Replaying the enlarged proof is an independent obligation. *)
Theorem bx_new_case_requires_replay:
  let old = bx_sample 11 23 [];
      rows = old.cases ++ [(97,[0;23])];
      revised = old with <| cases := rows; selections := old.selections ++ [1];
                            proof_id := 240 |>;
      replay = (λj. j.proof_id = old.proof_id ∨ (j.proof_id = 240 ∧ extra));
      current = (λj:bx_job. (old.scope,rows))
  in bx_picks old ∧ bx_picks revised ∧ replay old ∧
     ~bx_claim replay current old ∧ (bx_claim replay current revised <=> extra)
Proof
  EVAL_TAC >> Cases_on `extra` >> simp[]
QED

Theorem bx_ticket_observable:
  let a = bx_sample 11 23 []; b = bx_sample 12 23 [];
      run = bx_run (λj. T) (λj. (j.scope,j.cases)) bx_live bx_empty;
      first = (λ(store,rs). (FST (HD rs)).ticket)
  in bx_independent a b ∧
     OPTION_MAP first (run [a;b]) = SOME 31 ∧ OPTION_MAP first (run [b;a]) = SOME 32
Proof
  EVAL_TAC
QED

Theorem bx_conflicting_read:
  let a = bx_sample 11 23 []; b = bx_sample 12 3 [(11,23)];
      run = bx_run (λj. T) (λj. (j.scope,j.cases)) bx_live bx_empty
  in a.object_key <> b.object_key ∧ ~bx_independent a b ∧
     IS_SOME (run [a;b]) ∧ run [b;a] = NONE
Proof
  EVAL_TAC
QED

Theorem bx_conflicting_version:
  let a = bx_sample 11 23 []; b = (bx_sample 11 3 []) with expected_version := 1;
      run = bx_run (λj. T) (λj. (j.scope,j.cases)) bx_live bx_empty
  in ~bx_independent a b ∧ IS_SOME (run [a;b]) ∧ run [b;a] = NONE
Proof
  EVAL_TAC
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "receiptExchange");
