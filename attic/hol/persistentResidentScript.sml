Theory persistentResident
Ancestors
  persistentStep dynamicMachine list rich_list arithmetic pair

(* A tape stores the event and the full resulting typed-machine checkpoint.
   Its n'th symbol is an input to the logic even for an infinite session. *)
Definition ps_at_def:
  ps_at start tape 0 = start /\ ps_at start tape (SUC i) = SND (tape i)
End
Definition ps_live_def:
  ps_live step start tape <=>
    !i. step (ps_at start tape i) (FST (tape i)) (SND (tape i))
End
Definition ps_view_def:
  ps_view step start n xs <=>
    LENGTH xs = n /\
    !i. i < n ==> step (ps_at start (λj. EL j xs) i) (FST (EL i xs)) (SND (EL i xs))
End
Definition ps_tower_def:
  ps_tower step start obs <=>
    (!n. ps_view step start n (obs n)) /\ (!n. TAKE n (obs (SUC n)) = obs n)
End
Definition ps_diagonal_def:
  ps_diagonal obs i = EL i (obs (SUC i))
End

Theorem ps_prior_checkpoint:
  i < n ==> ps_at start (λj. EL j (GENLIST f n)) i = ps_at start f i
Proof
  Cases_on `i` >> simp[ps_at_def] >> metis_tac[EL_GENLIST,LESS_TRANS,prim_recTheory.LESS_SUC_REFL]
QED

Theorem ps_generated_view:
  ps_view step start n (GENLIST f n) <=>
  !i. i < n ==> step (ps_at start f i) (FST (f i)) (SND (f i))
Proof simp[ps_view_def,ps_prior_checkpoint]
QED

Theorem ps_live_iff_finite:
  ps_live step start f <=> !n. ps_view step start n (GENLIST f n)
Proof
  simp[ps_live_def,ps_generated_view] >> metis_tac[prim_recTheory.LESS_SUC_REFL]
QED

Theorem ps_observations_cohere:
  ps_live step start f ==> ps_tower step start (GENLIST f)
Proof
  simp[ps_tower_def,TAKE_GENLIST,MIN_DEF,ps_live_iff_finite]
QED

(* Compute each successive symbol from its first appearance. There is no
   infinite-run selection principle in this construction: successive views
   already agree on their common event history and saved checkpoints. *)
Triviality ps_take_last:
 LENGTH l = SUC n ==> l = SNOC (EL n l) (TAKE n l)
Proof
 strip_tac >> `n < LENGTH l` by decide_tac >>
 drule TAKE_EL_SNOC >> simp[GSYM ADD1,TAKE_LENGTH_ID_rwt]
QED

Theorem ps_restore_diagonal:
  ps_tower step start obs ==> !n. obs n = GENLIST (ps_diagonal obs) n
Proof
  rw[ps_tower_def] >>
  `!n. LENGTH (obs n) = n` by fs[ps_view_def] >>
  Induct_on `n` >- metis_tac[LENGTH_NIL,GENLIST_0] >>
  simp[GENLIST,ps_diagonal_def] >> metis_tac[ps_take_last]
QED

Theorem ps_diagonal_generated:
  ps_diagonal (GENLIST f) = f
Proof simp[FUN_EQ_THM,ps_diagonal_def]
QED

Theorem ps_inverse_limit:
  ps_tower step start obs <=>
    ?!f. ps_live step start f /\ !n. obs n = GENLIST f n
Proof
  eq_tac >> strip_tac
  >- (drule ps_restore_diagonal >> strip_tac >>
      `ps_live step start (ps_diagonal obs)`
        by (rw[ps_live_iff_finite] >> metis_tac[ps_tower_def]) >>
      simp[EXISTS_UNIQUE_THM] >> conj_tac
      >- (qexists_tac `ps_diagonal obs` >> simp[]) >>
      rpt strip_tac >> metis_tac[FUN_EQ_THM,ps_diagonal_generated]) >>
  fs[EXISTS_UNIQUE_THM] >> metis_tac[FUN_EQ_THM,ps_observations_cohere]
QED

Theorem ps_shift_at:
  ps_at (ps_at start f n) (λj. f (j+n)) i = ps_at start f (i+n)
Proof Cases_on `i` >> simp[ps_at_def,ADD_CLAUSES]
QED

Theorem ps_resume:
  ps_live step start f ==>
    ps_live step (ps_at start f n) (λj. f (j+n)) /\
    !m. GENLIST f (m+n) = GENLIST f n ++ GENLIST (λj. f (j+n)) m
Proof
  simp[ps_live_def,ps_shift_at,GENLIST_APPEND,GENLIST_FUN_EQ,ADD_COMM]
QED

(* A stored prefix can be forked by a different lawful infinite suffix from
   its exact last checkpoint, including its held evidence and frames. *)
Definition ps_splice_def:
  ps_splice n f g i = if i < n then f i else g (i-n)
End

Theorem ps_splice_at:
  ps_at start (ps_splice n f g) i =
    if i < n then ps_at start f i else ps_at (ps_at start f n) g (i-n)
Proof
  Cases_on `i` >> Cases_on `n` >> rw[ps_at_def,ps_splice_def] >>
  fs[ps_at_def,ps_splice_def,arithmeticTheory.SUB] >> TRY decide_tac >>
  TRY (`n' = n''` by decide_tac >> gvs[ps_at_def]) >>
  `n' - n'' = SUC (n' - SUC n'')` by decide_tac >> simp[ps_at_def]
QED

Theorem ps_fork_at_cut:
  ps_view step start n (GENLIST f n) /\ ps_live step (ps_at start f n) g ==>
  ps_live step start (ps_splice n f g) /\
  GENLIST (ps_splice n f g) n = GENLIST f n /\
  !i. ps_splice n f g (i+n) = g i
Proof
  simp[ps_generated_view,ps_live_def,GENLIST_FUN_EQ,ps_splice_at,ps_splice_def] >>
  metis_tac[]
QED

(* Specialize to the actual machine. Local effects, externally checked offers,
   restart after a returned value, and parked idle are its observation alphabet. *)
Theorem ps_scoped_session:
  resident_scoped start /\ ps_live (resident_tick H admit policy) start f ==>
  !i. resident_scoped (ps_at start f i)
Proof
  strip_tac >> Induct >> simp[ps_at_def] >>
  metis_tac[ps_live_def,persistent_preservation]
QED

Theorem resident_session_reconstruction:
  resident_scoped start ==>
  (ps_tower (resident_tick H admit policy) start obs <=>
    ?!f. ps_live (resident_tick H admit policy) start f /\
         (!i. resident_scoped (ps_at start f i)) /\
         !n. obs n = GENLIST f n)
Proof
  strip_tac >> simp[ps_inverse_limit,EXISTS_UNIQUE_THM] >> metis_tac[ps_scoped_session]
QED

Definition ps_loop_tape_def:
  ps_loop_tape v i =
   ((if SND (loop_index i)
      then TickLocal [Performed DAsk v (Granted v (FST (loop_index i)))]
      else TickRestart v):num resident_event,loop_state v (loop_index (SUC i)))
End

Theorem ps_loop_at:
  ps_at (loop_state v (loop_index 0)) (ps_loop_tape v) i = loop_state v (loop_index i)
Proof Cases_on `i` >> simp[ps_at_def,ps_loop_tape_def]
QED

Theorem unbounded_owner_session:
  ps_live (resident_tick (λw cmd arg. (SUC w,Granted arg w)) admit
            (λw v. SOME loop_body)) (loop_state v (loop_index 0)) (ps_loop_tape v) /\
  (!n. ps_at (loop_state v (loop_index 0)) (ps_loop_tape v) (n+n) =
       (n,MEnd (Returned v),[])) /\
  (!n. FST (ps_loop_tape v (SUC (n+n))) = TickLocal [Performed DAsk v (Granted v n)])
Proof
  simp[ps_live_def,ps_loop_at,ps_loop_tape_def,persistent_loop,loop_positions,loop_state_def]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "persistentResident");
