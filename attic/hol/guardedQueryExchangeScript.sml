Theory guardedQueryExchange
Ancestors guardedQueryWrite interactionNet foliationSettlement fiberEvidence regraftGuard
          scopedOperationProgram numpair list option pair arithmetic

(* A transaction obtains its mutable extra inputs through a declared read
   projection. The interpreter can compute the query cut, reached survey
   tickets, evidence and current grant from those inputs. The target version,
   old payload and attached receipt journal are separately read at commit.
   A grant or clock that can change between these transactions has to be
   represented by such an input for the footprint theorem to apply. *)
Definition gqx_local_def:
  gqx_local k (w,a,e,base,pin,start) read inputs object =
    case read inputs of (mode,demands,facts,image,lookup,current,active) =>
      gqw_run mode demands facts (pin,start,[w;a;k;e],base) image
        lookup current active object
End

Definition gqx_exec_def:
  gqx_exec k deps snap read store =
    let reply = gqx_local k snap read (MAP store deps) (store k)
    in (FST reply,iwrite k (SND reply) store)
End

(* Each run reports replies chronologically. The exchange theorems swap
   the second run’s reply components to compare the same two clients. *)
Definition gqx_pair_def:
  gqx_pair left right store =
    let a = left store; b = right (SND a)
    in ((FST a,FST b),SND b)
End

Triviality gqx_read_frame:
  ~MEM k deps ==> MAP (iwrite k value store) deps = MAP store deps
Proof
  simp[MAP_EQ_f,iwrite_def] >> metis_tac[]
QED

Triviality gqx_update_commute:
  k <> j ==> iwrite k v (iwrite j w s) = iwrite j w (iwrite k v s)
Proof simp[FUN_EQ_THM,iwrite_def] >> metis_tac[]
QED

Theorem gqx_outside:
  ~MEM k observed ==>
  MAP (SND (gqx_exec k deps snap read s)) observed = MAP s observed
Proof simp[gqx_exec_def,gqx_read_frame]
QED

Theorem gqx_observer_frame:
  (!s. observe s = view (MAP s watched)) /\ ~MEM k watched ==>
  observe (SND (gqx_exec k deps snap read s)) = observe s
Proof metis_tac[gqx_outside]
QED

Theorem gqx_independent_transactions:
  k <> j /\ ~MEM k rightDeps /\ ~MEM j leftDeps ==>
  let left = gqx_exec k leftDeps leftSnap leftRead;
      right = gqx_exec j rightDeps rightSnap rightRead;
      lr = gqx_pair left right store; rl = gqx_pair right left store
  in FST lr = (SND (FST rl),FST (FST rl)) /\ SND lr = SND rl
Proof
  strip_tac >> simp[gqx_pair_def,gqx_exec_def,gqx_read_frame] >>
  `!v. iwrite k v store j = store j` by simp[iwrite_def] >>
  `!v. iwrite j v store k = store k` by simp[iwrite_def] >>
  simp[gqx_update_commute]
QED

Triviality gqx_two_updates_exact:
  k <> j ==>
  (iwrite j b (iwrite k a store) = iwrite k x (iwrite j y store) <=>
   a = x /\ b = y)
Proof
  strip_tac >> eq_tac
  >- (simp[FUN_EQ_THM] >> strip_tac >>
      first_x_assum (fn th => mp_tac (Q.SPEC ‘k’ th) >> mp_tac (Q.SPEC ‘j’ th)) >>
      simp[iwrite_def]) >>
  strip_tac >> gvs[gqx_update_commute]
QED

(* On distinct targets this is an iff, even for overlapping read sets.
   Projecting the final store at each target recovers that job's sealed
   state. Comparing replies by job recovers the other half of its result. *)
Theorem gqx_exchange_exact:
  k <> j ==>
  let l = gqx_exec k dl sl fl; r = gqx_exec j dr sr fr;
      lr = gqx_pair l r store; rl = gqx_pair r l store;
      afterL = SND (l store); afterR = SND (r store)
  in
    (FST lr = (SND (FST rl),FST (FST rl)) /\ SND lr = SND rl <=>
     gqx_local k sl fl (MAP afterR dl) (afterR k) =
       gqx_local k sl fl (MAP store dl) (store k) /\
     gqx_local j sr fr (MAP afterL dr) (afterL j) =
       gqx_local j sr fr (MAP store dr) (store j))
Proof
  strip_tac >> simp[gqx_pair_def,gqx_exec_def,gqx_two_updates_exact] >> metis_tac[PAIR]
QED

(* Concrete readers execute the open Bool × Nat source from guardedQueryWrite.
   A publication can supply a ready leaf, and the typed primitive read is
   retained in the sealed derivation of a successful write. *)
Definition gqx_pin_def:
  gqx_pin branch = GQWAt 3 branch gqw_source (0n,0n) 0
End
Definition gqx_snap_def:
  gqx_snap branch = (1n,2n,6n,0n,gqx_pin branch,0n)
End
Definition gqx_offer_def:
  gqx_offer k branch bit payload =
    let value = npair bit payload;
        history = [((5n,SONat,SOPair SOBool SONat,0n),value)]
    in (T,[],[],(gqx_pin branch,1n,[(7n,11n)],history,
                 so_run [] [] [(value,[])] gqw_source),
        (λi. if i = 7 then SOME 11n else NONE),[1n;2;k;6],T)
End
Definition gqx_seal_def:
  gqx_seal branch n =
    (gqx_pin branch,0n,1n,[(7n,11n)],[((5n,SONat,SOPair SOBool SONat,0n),npair 1 n)],n)
End

(* Tie these checked examples to the actual walk of the captured source.
   Its only primitive reads the branch's offered pair at the typed key. *)
Theorem gqx_offer_reopens:
  gqx_local k (gqx_snap branch) (K (gqx_offer k branch bit n)) inputs object =
  gqw_reopen T [] [] (gqx_pin branch,0,[1;2;k;6],0) 3 branch gqw_source (0n,0n) 0 1
    (λtrail result. [(7n,11n)]) (λsource root. (source,[],[])) 1
    (λkey. if key = (5,SONat,SOPair SOBool SONat,0) then SOME (npair bit n) else NONE)
    (λi. if i = 7 then SOME 11n else NONE) [1;2;k;6] T object
Proof
  simp[gqx_local_def,gqx_snap_def,gqx_offer_def,gqx_pin_def,gqw_reopen_def,
       SIMP_RULE (srw_ss()) [LET_THM] gqw_physical_cut]
QED

Theorem gqx_example_ready:
  gqx_local k (gqx_snap branch) (K (gqx_offer k branch 1 n)) inputs (0,old,archive) =
  (GQWWrite n,(1,n,gqx_seal branch n::archive))
Proof
  simp[gqx_local_def,gqx_snap_def,gqx_offer_def,gqx_seal_def,gqw_source_replies,
       gqw_run_def,gqw_decide_def,gqw_current_def,gqw_query_def,so_value_def,
       regraft_fiber_def,regraft_decision_def,regraft_step_def,evidence_ready_def,demand_mask_def]
QED

Theorem gqx_example_refused:
  version <> 0 ==>
  gqx_local k (gqx_snap branch) (K (gqx_offer k branch bit n)) inputs (version,old,archive) =
  (GQWGate 3,(version,old,archive))
Proof
  strip_tac >> simp[gqx_local_def,gqx_snap_def,gqx_offer_def,gqw_run_def,gqw_decide_def,
       regraft_fiber_def,regraft_decision_def]
QED

Definition gqx_ready_def:
  gqx_ready k branch n = gqx_exec k [] (gqx_snap branch) (K (gqx_offer k branch 1 n))
End

Theorem gqx_same_target_exact:
  store k = (0,old,archive) ==>
  let l = gqx_ready k bl x; r = gqx_ready k br y;
      lr = gqx_pair l r store; rl = gqx_pair r l store
  in FST lr = (GQWWrite x,GQWGate 3) /\ FST rl = (GQWWrite y,GQWGate 3) /\
     FST lr <> (SND (FST rl),FST (FST rl)) /\
     SND lr k = (1,x,gqx_seal bl x::archive) /\
     SND rl k = (1,y,gqx_seal br y::archive) /\
     ((FST (SND (SND lr k)) = FST (SND (SND rl k))) <=> x = y) /\
     ((SND lr = SND rl) <=> bl = br /\ x = y) /\
     (!other. other <> k ==> SND lr other = store other /\ SND rl other = store other)
Proof
  strip_tac >>
  simp[gqx_pair_def,gqx_ready_def,gqx_exec_def,gqx_example_ready,gqx_example_refused,iwrite_def] >>
  simp[FUN_EQ_THM,gqx_seal_def,gqx_pin_def,iwrite_def] >>
  eq_tac >- (disch_then (qspec_then ‘k’ mp_tac) >> simp[]) >> simp[]
QED

Triviality gqx_example_false:
  gqx_local k (gqx_snap branch) (K (gqx_offer k branch 0 n)) inputs (0,old,archive) =
  (GQWFalse,(0,old,archive))
Proof
  simp[gqx_local_def,gqx_snap_def,gqx_offer_def,gqw_source_replies,
       gqw_run_def,gqw_decide_def,gqw_current_def,gqw_query_def,so_value_def,
       regraft_fiber_def,regraft_decision_def,evidence_ready_def,demand_mask_def]
QED

(* The guard is supplied by the open primitive at address 5. Its reply is
   true exactly while the watched object has its initial version. *)
Definition gqx_follow_def:
  gqx_follow watched k branch n = gqx_exec k [watched] (gqx_snap branch)
    (λrows. gqx_offer k branch (if FST (HD rows) = 0 then 1 else 0) n)
End

Triviality gqx_follow_read:
  gqx_follow watched k branch n store =
    gqx_exec k [] (gqx_snap branch)
      (K (gqx_offer k branch (if FST (store watched) = 0 then 1 else 0) n)) store
Proof simp[gqx_follow_def,gqx_exec_def,gqx_local_def,gqx_snap_def]
QED

Theorem gqx_distinct_targets_read_interference:
  a <> b /\ store a = (0,oldA,auditA) /\ store b = (0,oldB,auditB) ==>
  let left = gqx_ready a bl x; right = gqx_follow a b br y;
      lr = gqx_pair left right store; rl = gqx_pair right left store
  in FST lr = (GQWWrite x,GQWFalse) /\ FST rl = (GQWWrite y,GQWWrite x) /\
     SND lr b = (0,oldB,auditB) /\ SND rl b = (1,y,gqx_seal br y::auditB) /\
     SND lr a = SND rl a /\ SND lr <> SND rl
Proof
  strip_tac >> simp[gqx_pair_def,gqx_follow_read,gqx_ready_def,gqx_exec_def,
                     gqx_example_ready,gqx_example_false,iwrite_def] >>
  simp[FUN_EQ_THM,iwrite_def] >> qexists_tac ‘b’ >> simp[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "guardedQueryExchange");
