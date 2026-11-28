Theory interactionFoliationArchive
Ancestors interactionFoliationRegrade interactionFoliationProbe list option pair

(* A decoder must work for all images admitted for this receiver. The earlier
   report can contain arbitrary certificate bytes, scalar returns and stamps. *)
Definition ifa_recovers_def:
  ifa_recovers possible report inputs visible grade live decode <=>
    !s word v. possible s /\ EVERY inputs word /\ visible v ==>
      (decode (report s) word v <=> ifp_run (grade s) (live s) word v)
End

Theorem ifa_reconstruction:
  (?decode. ifa_recovers possible report inputs visible grade live decode) <=>
  (!s t. possible s /\ possible t /\ report s = report t ==>
     ifp_agree inputs visible (grade s) (live s) (grade t) (live t))
Proof
  eq_tac
  >- (simp[ifa_recovers_def,ifp_agree_def] >> metis_tac[]) >>
  strip_tac >>
  qexists_tac `λr word v. ?s. possible s /\ report s = r /\ ifp_run (grade s) (live s) word v` >>
  simp[ifa_recovers_def] >> fs[ifp_agree_def] >> metis_tac[]
QED

Theorem ifa_inert_prefix:
  EVERY (λa. ~live a) word ==> ifp_run g live word = live
Proof simp[FUN_EQ_THM,ifp_available_after,EVERY_MEM] >> metis_tac[]
QED

(* A growing custodian may run a different program at every reached cut.
   Even interleaving arbitrarily many probes of fresh ports cannot disturb
   old visible futures when the intervening changes pass their local checks. *)
Theorem ifa_growth_padding:
  EVERY (λa. ~live a) (ifg_probes turns) /\
  ifg_drive inputs visible change (g,live) turns = SOME (h,m) ==>
    ifp_agree inputs visible g live h m
Proof
  strip_tac >>
  `ifp_agree inputs visible g live g live` by simp[ifp_agree_def] >>
  `ifp_agree inputs visible g (ifp_run g live (ifg_probes turns)) h m`
    by metis_tac[ifg_interleaved_futures] >>
  metis_tac[ifa_inert_prefix]
QED

Definition ifa_original_def:
  ifa_original (a:num) <=> a = 11 \/ a = 22
End

(* We inspect the same named port on the two branches. Grade labels never
   appear in the observation. Both old offers and all old proof words can
   be identical, even after each side has grown independently. *)
Theorem ifa_split_merge:
  EVERY (λa. ~ifa_original a) (ifg_probes xs) /\
  EVERY (λa. ~ifa_original a) (ifg_probes ys) /\
  ifg_drive (K T) (λv. v = 11) c (I,ifa_original) xs = SOME (g,l) /\
  ifg_drive (K T) (λv. v = 11) d (K (0:num),ifa_original) ys = SOME (h,m) ==>
    l 11 /\ m 11 /\ ifp_run g l [22] 11 /\ ~ifp_run h m [22] 11
Proof
  strip_tac >>
  `ifp_agree (K T) (λv. v = 11) I ifa_original g l` by metis_tac[ifa_growth_padding] >>
  `ifp_agree (K T) (λv. v = 11) (K (0:num)) ifa_original h m` by metis_tac[ifa_growth_padding] >>
  rpt (qpat_x_assum `ifp_agree _ _ _ _ _ _` (fn th =>
    let val all = PURE_REWRITE_RULE[ifp_agree_def] th in
      assume_tac (Q.SPECL [`[]`,`11`] all) >>
      assume_tac (Q.SPECL [`[22]`,`11`] all)
    end)) >>
  fs[ifp_run_def,ifp_fire_def,ifa_original_def] >> metis_tac[]
QED
