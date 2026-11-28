Theory conversionSpineReplay
Ancestors
  list option pair arithmetic

(* A command is stable archive input. The step function consults the
   receiving program and evidence at the numbered cut. A photograph
   carries the expected observation; the receiver recomputes the frame. *)
Definition dsa_record_def:
  dsa_record step (n:num) s [] = ([],s) /\
  dsa_record step n s (i::is) =
    let (obs,t) = step n s i;
        (tape,u) = dsa_record step (SUC n) t is
    in ((i,obs)::tape,u)
End

Definition dsa_run_def:
  dsa_run step (n:num) s [] = ([],s,NONE) /\
  dsa_run step n s ((i,want)::xs) =
    let (got,t) = step n s i in
      if got = want then
        let (kept,u,why) = dsa_run step (SUC n) t xs in
          ((i,want)::kept,u,why)
      else ([],s,SOME (n,i,want,got))
End

Theorem dsa_record_commands:
  !is n s. MAP FST (FST (dsa_record step n s is)) = is
Proof
  Induct >> simp[dsa_record_def] >> rpt gen_tac >>
  Cases_on `step n s h` >> simp[] >>
  Cases_on `dsa_record step (SUC n) r is` >> first_x_assum (qspecl_then [`SUC n`,`r`] mp_tac) >> simp[]
QED

Theorem dsa_record_append:
  !is js n s.
    dsa_record step n s (is ++ js) =
      let (xs,t) = dsa_record step n s is;
          (ys,u) = dsa_record step (n + LENGTH is) t js
      in (xs ++ ys,u)
Proof
  Induct >> simp[dsa_record_def]
  >- (rpt gen_tac >> Cases_on `dsa_record step n s js` >> simp[]) >>
  rpt gen_tac >> Cases_on `step n s h` >> simp[] >>
  Cases_on `dsa_record step (SUC n) r is` >> simp[] >>
  Cases_on `dsa_record step (SUC (n + LENGTH is)) r' js` >> simp[ADD_CLAUSES]
QED

(* A successful prefix must regenerate verbatim at its new location.
   The rest of the archive either ends there or starts with the first
   command whose actual response differs. *)
Definition dsa_stops_def:
  (dsa_stops step n s [] why <=> why = NONE) /\
  (dsa_stops step n s ((i,want)::tail) why <=>
    FST (step n s i) <> want /\
    why = SOME (n,i,want,FST (step n s i)))
End

Definition dsa_explains_def:
  dsa_explains step n s xs kept u why <=>
    dsa_record step n s (MAP FST kept) = (kept,u) /\
    ?tail. xs = kept ++ tail /\
      dsa_stops step (n + LENGTH kept) u tail why
End

Theorem dsa_explains_nil:
  dsa_explains step n s [] kept u why <=>
  kept = [] /\ u = s /\ why = NONE
Proof
  Cases_on `kept` >> simp[dsa_explains_def,dsa_record_def,dsa_stops_def] >> metis_tac[]
QED

Theorem dsa_explains_cons:
  dsa_explains step n s ((i,want)::xs) kept u why <=>
  case kept of
    [] => u = s /\ why = SOME (n,i,want,FST (step n s i)) /\
          FST (step n s i) <> want
  | (j,v)::t => i = j /\ want = v /\ FST (step n s j) = v /\
          dsa_explains step (SUC n) (SND (step n s j)) xs t u why
Proof
  Cases_on `kept`
  >- (simp[dsa_explains_def,dsa_record_def,dsa_stops_def] >> metis_tac[]) >>
  PairCases_on `h` >> Cases_on `step n s h0` >>
  rename1 `step n s h0 = (answer,next)` >>
  Cases_on `dsa_record step (SUC n) next (MAP FST t)` >>
  simp[dsa_explains_def,dsa_record_def,ADD_CLAUSES] >> metis_tac[]
QED

Theorem dsa_run_exact:
  !xs n s kept u why.
  dsa_run step n s xs = (kept,u,why) <=> dsa_explains step n s xs kept u why
Proof
  Induct >- (simp[dsa_run_def,dsa_explains_nil] >> metis_tac[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[dsa_explains_cons,dsa_run_def] >>
  Cases_on `step n s h0` >> rename1 `step n s h0 = (answer,next)` >> simp[] >>
  first_x_assum (qspecl_then [`SUC n`,`next`] assume_tac) >>
  Cases_on `dsa_run step (SUC n) next xs` >>
  rename1 `dsa_run _ _ _ _ = (prefix,rest)` >> Cases_on `rest` >>
  Cases_on `kept` >> TRY (PairCases_on `h`) >>
  rw[] >> gvs[] >> metis_tac[FST,SND]
QED

Theorem dsa_success:
  dsa_run step n s xs = (xs,u,NONE) <=>
  dsa_record step n s (MAP FST xs) = (xs,u)
Proof simp[dsa_run_exact,dsa_explains_def,dsa_stops_def]
QED

Theorem dsa_run_append:
  !xs ys n s. dsa_run step n s (xs ++ ys) =
    let (kept,t,why) = dsa_run step n s xs in
      if IS_SOME why then (kept,t,why) else
        let (more,u,failure) = dsa_run step (n + LENGTH xs) t ys
        in (kept ++ more,u,failure)
Proof
  Induct >> simp[dsa_run_def]
  >- (rpt gen_tac >> Cases_on `dsa_run step n s ys` >> Cases_on `r` >> gvs[]) >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  simp[dsa_run_def] >> Cases_on `step n s h0` >> simp[] >>
  Cases_on `dsa_run step (SUC n) r xs` >> Cases_on `r'` >> simp[ADD_CLAUSES] >>
  Cases_on `dsa_run step (SUC (n + LENGTH xs)) q'' ys` >> Cases_on `r'` >>
  rw[] >> gvs[]
QED

Theorem dsa_stops_none:
  !xs. dsa_stops step n s xs NONE <=> xs = []
Proof Cases >> simp[dsa_stops_def] >> PairCases_on `h` >> simp[dsa_stops_def]
QED

Theorem dsa_stops_some:
  !xs. dsa_stops step n s xs (SOME (j,i,want,got)) <=>
    (?tail. xs = (i,want)::tail) /\ j = n /\
    got = FST (step n s i) /\ got <> want
Proof
  Cases >> simp[dsa_stops_def] >> PairCases_on `h` >>
  simp[dsa_stops_def] >> eq_tac >> rw[] >> gvs[]
QED

Theorem dsa_failure:
  dsa_run step n s xs = (kept,u,SOME (j,i,want,got)) <=>
  dsa_record step n s (MAP FST kept) = (kept,u) /\
  (?tail. xs = kept ++ (i,want)::tail) /\ j = n + LENGTH kept /\
  FST (step j u i) = got /\ got <> want
Proof
  simp[dsa_run_exact,dsa_explains_def,dsa_stops_some] >>
  eq_tac >> rw[] >> gvs[] >> metis_tac[]
QED

(* It suffices to inspect commands reached by a locally reconstructed
   prefix. The first newly blocked offer, changed clock, case mismatch or
   disconnected reply gives a finite counterexample to this condition. *)
Theorem dsa_all_cuts:
  (?u. dsa_run step n s xs = (xs,u,NONE)) <=>
  !pre i want tail t.
    xs = pre ++ (i,want)::tail /\
    dsa_record step n s (MAP FST pre) = (pre,t) ==>
    FST (step (n + LENGTH pre) t i) = want
Proof
  eq_tac
  >- (rpt strip_tac >> CCONTR_TAC >>
      `dsa_run step n s (pre ++ (i,want)::tail) =
         (pre,t,SOME (n + LENGTH pre,i,want,FST (step (n + LENGTH pre) t i)))`
         by simp[dsa_failure] >> gvs[]) >>
  strip_tac >> Cases_on `dsa_run step n s xs` >>
  rename1 `dsa_run _ _ _ _ = (kept,rest)` >> Cases_on `rest` >>
  rename1 `dsa_run _ _ _ _ = (kept,u,why)` >> Cases_on `why`
  >- (fs[dsa_run_exact,dsa_explains_def,dsa_stops_none] >> metis_tac[]) >>
  PairCases_on `x` >> fs[dsa_failure] >> metis_tac[]
QED

(* If the middle receiver can reproduce the original photograph, the
   commands typed at that middle frame produce the same receipt archive.
   Rechecking that archive at a third cut determines its actual residual
   state, even when each receiver has different private states and edits. *)
Theorem dsa_transfer_composes:
  dsa_record old n s commands = (archive,u) /\
  dsa_run middle m t archive = (archive,v,NONE) /\
  dsa_run final k z (FST (dsa_record middle m t commands)) =
     (FST (dsa_record middle m t commands),last,NONE) ==>
  dsa_run final k z archive = (archive,last,NONE)
Proof
  strip_tac >>
  `MAP FST archive = commands` by metis_tac[dsa_record_commands,FST] >>
  `dsa_record middle m t commands = (archive,v)` by metis_tac[dsa_success] >>
  gvs[]
QED
