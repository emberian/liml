Theory conversionSpineFusionReplay
Ancestors conversionSpineFusion conversionSpineReplay list option pair arithmetic

(* The receiver supplies a fresh implementation and evidence at each index.
   Indexing the resident state connects the same clock of numbered attempts
   to live continuation experiments and replayed captures. *)
Definition dfr_feed_def:
  dfr_feed step (n:num,s) i = (FST (step n s i), SOME (SUC n,SND (step n s i)))
End

Definition dfr_equivalent_def:
  dfr_equivalent cut step cut' step' n s t <=>
    csf_equivalent (UNCURRY cut) (dfr_feed step) (n,s)
                   (UNCURRY cut') (dfr_feed step') (n,t)
End

Theorem dfr_unfold:
  dfr_equivalent cut step cut' step' n s t <=>
  cut n s = cut' n t /\ !i. FST (step n s i) = FST (step' n t i) /\
    dfr_equivalent cut step cut' step' (SUC n) (SND (step n s i)) (SND (step' n t i))
Proof
  simp[dfr_equivalent_def] >> CONV_TAC (LAND_CONV (REWR_CONV csf_unfold)) >>
  simp[csf_law_def,dfr_feed_def]
QED

(* A single corrupt, stale, or edited receipt stops both machines at their
   corresponding frames. The diagnostic retains the actual received word,
   the expected word and the first failing archive offset. *)
Theorem dfr_replay_preserved:
  !xs n s t. dfr_equivalent cut step cut' step' n s t ==>
  ?kept u v why.
    dsa_run step n s xs = (kept,u,why) /\
    dsa_run step' n t xs = (kept,v,why) /\
    dfr_equivalent cut step cut' step' (n + LENGTH kept) u v
Proof
  Induct >- simp[dsa_run_def] >>
  gen_tac >> PairCases_on `h` >> rpt strip_tac >>
  qpat_x_assum `dfr_equivalent _ _ _ _ _ _ _` (fn th =>
     assume_tac th >> assume_tac (iffLR dfr_unfold |> C MATCH_MP th)) >>
  Cases_on `step n s h0` >> rename1 `step n s h0 = (answer,u)` >>
  Cases_on `step' n t h0` >> rename1 `step' n t h0 = (answer',v)` >>
  `answer = answer' /\ dfr_equivalent cut step cut' step' (SUC n) u v` by metis_tac[FST,SND] >>
  Cases_on `answer = h1` >> gvs[dsa_run_def] >>
  first_x_assum (qspecl_then [`SUC n`,`u`,`v`] mp_tac) >> simp[] >>
  strip_tac >> fs[ADD_CLAUSES]
QED

Definition dfr_archives_def:
  dfr_archives cut step cut' step' n s t <=>
    !xs. ?kept u v why.
      dsa_run step n s xs = (kept,u,why) /\ dsa_run step' n t xs = (kept,v,why) /\
      cut (n + LENGTH kept) u = cut' (n + LENGTH kept) v
End

Theorem dfr_archives_unfold:
  dfr_archives cut step cut' step' n s t ==>
  cut n s = cut' n t /\ !i. FST (step n s i) = FST (step' n t i) /\
    dfr_archives cut step cut' step' (SUC n) (SND (step n s i)) (SND (step' n t i))
Proof
  simp[dfr_archives_def] >> strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[dsa_run_def]) >>
  gen_tac >> Cases_on `step n s i` >> rename1 `step n s i = (answer,u)` >>
  Cases_on `step' n t i` >> rename1 `step' n t i = (other,v)` >>
  `answer = other` by
    (first_x_assum (qspec_then `[(i,answer)]` mp_tac) >>
     Cases_on `answer = other` >> simp[dsa_run_def]) >>
  gvs[] >> gen_tac >>
  first_x_assum (qspec_then `(i,answer)::xs` mp_tac) >>
  Cases_on `dsa_run step (SUC n) u xs` >> rename1 `dsa_run _ _ _ _ = (keep,z)` >> Cases_on `z` >>
  Cases_on `dsa_run step' (SUC n) v xs` >> rename1 `dsa_run step' _ _ _ = (keep',z)` >> Cases_on `z` >>
  simp[dsa_run_def,ADD_CLAUSES]
QED

(* Complete finite archive observations and live experiments have exactly
   the same discriminating power, provided the replay client can inspect
   the cut at which validation stopped, even on a successful empty replay. *)
Theorem dfr_archive_exact:
  dfr_equivalent cut step cut' step' n s t <=> dfr_archives cut step cut' step' n s t
Proof
  eq_tac
  >- (rw[dfr_archives_def] >> metis_tac[dfr_replay_preserved,dfr_unfold]) >>
  simp[dfr_equivalent_def,csf_bisimulation] >> strip_tac >>
  qexists_tac `λ(k,x) (m,y). k = m /\ dfr_archives cut step cut' step' k x y` >>
  simp[csf_bisim_def,csf_law_def,FORALL_PROD,dfr_feed_def] >>
  metis_tac[dfr_archives_unfold]
QED
