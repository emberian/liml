Theory interactionFoliationProbe
Ancestors list pred_set pair option

(* A successful probe settles its whole clock fiber. Unavailable probes
   leave the state alone. Hidden inputs can still change visible offers. *)
Definition ifp_fire_def:
  ifp_fire grade live a v <=> live v /\ ~(live a /\ grade a = grade v)
End

Definition ifp_run_def:
  (ifp_run grade live [] = live) /\
  (ifp_run grade live (a::rest) = ifp_run grade (ifp_fire grade live a) rest)
End

Theorem ifp_available_after:
  !word live v. ifp_run grade live word v <=>
    live v /\ !a. MEM a word /\ live a ==> grade a <> grade v
Proof
  Induct >> simp[ifp_run_def,ifp_fire_def] >> metis_tac[]
QED

Definition ifp_agree_def:
  ifp_agree inputs visible g l h m <=>
    !word v. EVERY inputs word /\ visible v ==>
      (ifp_run g l word v <=> ifp_run h m word v)
End

Definition ifp_footprint_def:
  ifp_footprint inputs g live v a <=> inputs a /\ live a /\ g a = g v
End

Triviality ifp_initial:
  ifp_agree inputs visible g l h m /\ visible v ==> (l v <=> m v)
Proof
  rw[ifp_agree_def] >> first_x_assum (qspecl_then [`[]`,`v`] mp_tac) >>
  simp[ifp_run_def]
QED

Triviality ifp_probe:
  ifp_agree inputs visible g l h m /\ inputs a /\ visible v ==>
    (ifp_fire g l a v <=> ifp_fire h m a v)
Proof
  rw[ifp_agree_def] >> first_x_assum (qspecl_then [`[a]`,`v`] mp_tac) >>
  simp[ifp_run_def]
QED

Triviality ifp_filtered_run:
  EVERY inputs word ==>
  (ifp_run g l word v <=> l v /\ EVERY (λa. ~ifp_footprint inputs g l v a) word)
Proof
  simp[EVERY_MEM,ifp_footprint_def,ifp_available_after] >> metis_tac[]
QED

Theorem ifp_regrade_exact:
  ifp_agree inputs visible g l h m <=>
    (!v. visible v ==> (l v <=> m v)) /\
    (!v. visible v /\ l v ==>
      ifp_footprint inputs g l v = ifp_footprint inputs h m v)
Proof
  eq_tac
  >- (strip_tac >> conj_tac >- metis_tac[ifp_initial] >>
      rpt gen_tac >> strip_tac >>
      `m v` by metis_tac[ifp_initial] >>
      simp[FUN_EQ_THM,ifp_footprint_def] >> gen_tac >>
      Cases_on `inputs x` >> simp[] >>
      `ifp_fire g l x v = ifp_fire h m x v` by metis_tac[ifp_probe] >>
      fs[ifp_fire_def] >> metis_tac[]) >>
  strip_tac >> rw[ifp_agree_def] >>
  `l v = m v` by metis_tac[] >>
  qpat_x_assum `EVERY inputs word` (fn th => simp[MATCH_MP ifp_filtered_run th]) >>
  Cases_on `l v` >> simp[] >> metis_tac[]
QED

Theorem ifp_one_probe_complete:
  ifp_agree inputs visible g l h m <=>
    (!v. visible v ==> (l v <=> m v)) /\
    (!a v. inputs a /\ visible v ==>
      (ifp_fire g l a v <=> ifp_fire h m a v))
Proof
  simp[ifp_regrade_exact,FUN_EQ_THM,ifp_footprint_def,ifp_fire_def] >>
  metis_tac[]
QED

Theorem ifp_short_separator:
  ~ifp_agree inputs visible g l h m <=>
    ?word v. LENGTH word <= 1 /\ EVERY inputs word /\ visible v /\
      ifp_run g l word v <> ifp_run h m word v
Proof
  eq_tac
  >- (simp[ifp_one_probe_complete] >> strip_tac
      >- (qexistsl_tac [`[]`,`v`] >> simp[ifp_run_def]) >>
      qexistsl_tac [`[a]`,`v`] >> simp[ifp_run_def]) >>
  simp[ifp_agree_def] >> metis_tac[]
QED

Theorem ifp_full_lens:
  ifp_agree (K T) (K T) g l h m <=>
    (l = m) /\ (!a v. l a /\ l v ==> ((g a = g v) <=> (h a = h v)))
Proof
  simp[ifp_regrade_exact,ifp_footprint_def,FUN_EQ_THM] >> metis_tac[]
QED

(* The old domain may also lose names. The last conjunct says exactly
   which retired inputs an observer could use to distinguish that loss. *)
Theorem ifp_hidden_growth_exact:
  (!word v. EVERY inputs word /\ visible v ==>
    (ifp_run g grown word v <=> ifp_run g old (FILTER old word) v)) <=>
    (!v. visible v ==> (grown v <=> old v)) /\
    (!a v. inputs a /\ grown a /\ ~old a /\ visible v /\ old v ==>
       g a <> g v) /\
    (!a v. inputs a /\ old a /\ visible v /\ old v /\ g a = g v ==> grown a)
Proof
  simp[ifp_available_after,MEM_FILTER,EVERY_MEM] >>
  eq_tac
  >- (strip_tac >>
      first_assum (qspec_then `[]` assume_tac) >>
      first_x_assum (fn th => assume_tac (GEN ``a:'a`` (Q.SPEC `[a]` th))) >>
      fs[] >> metis_tac[]) >>
  metis_tac[]
QED
