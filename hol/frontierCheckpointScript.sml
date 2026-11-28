Theory frontierCheckpoint
Ancestors
  frontierReplay list option pair arithmetic sum

(* The residual is cut at the first historical answer that no longer
   replays. A later statement with a perfectly good certificate may have
   been requested only because of the stale answer. *)
Definition af_split_def:
  af_split db [] = ([],[]) /\
  af_split db ((q,a)::t) =
    if db q = SOME a then
      let (p,r) = af_split db t in ((q,a)::p,r)
    else ([],(q,a)::t)
End

Theorem af_split_spec:
  !t p r. af_split db t = (p,r) ==>
    t = p ++ r /\ af_valid db p /\
    (r = [] \/ ?q a tail. r = (q,a)::tail /\ db q <> SOME a)
Proof
  Induct_on `t` >- simp[af_split_def,af_valid_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> Cases_on `db h0 = SOME h1` >>
  Cases_on `af_split db t` >> rw[af_split_def] >> gvs[af_valid_def] >>
  metis_tac[]
QED

Theorem af_split_after_valid:
  !p t. af_valid db p ==>
    af_split db (p ++ t) = (p ++ FST (af_split db t), SND (af_split db t))
Proof
  Induct_on `p` >- simp[] >>
  gen_tac >> PairCases_on `h` >> rw[af_valid_def,af_split_def] >>
  Cases_on `af_split db t` >> fs[af_valid_def,af_split_def]
QED

(* No longer prefix of the original trace could have been reused. *)
Theorem af_longest:
  af_run step old s t u /\ af_split db t = (p,r) ==>
  (?m. af_run step db s p m) /\
  !prior suffix n. t = prior ++ suffix /\ af_run step db s prior n ==>
                    ?more. p = prior ++ more
Proof
  strip_tac >>
  `t = p ++ r /\ af_valid db p` by metis_tac[af_split_spec] >>
  conj_tac
  >- metis_tac[af_run_append,af_run_def] >>
  rpt strip_tac >>
  `af_valid db prior` by metis_tac[af_run_def] >>
  metis_tac[af_split_after_valid,PAIR_EQ]
QED

Theorem af_walk_add:
  !n s k. af_walk step db (n+k) s =
    let (past,m) = af_walk step db n s;
        (tail,u) = af_walk step db k m
    in (past ++ tail,u)
Proof
  Induct_on `n` >- (rw[af_walk_def] >> pairarg_tac >> simp[]) >>
  rpt gen_tac >> Cases_on `af_transition step db s`
  >- (Cases_on `k` >> simp[af_walk_def,ADD_CLAUSES]) >>
  PairCases_on `x` >> simp[af_walk_def,ADD_CLAUSES] >>
  Cases_on `af_walk step db n x2` >> simp[] >>
  Cases_on `af_walk step db k r` >> simp[] >>
  once_rewrite_tac[ADD_COMM] >> qpat_x_assum `!s k. _` (qspecl_then [`x2`,`k`] mp_tac) >> simp[]
QED

(* Once a changed response is reached, the same continuation is available
   as an open hole. Withheld evidence parks the runner there. A new answer
   resumes using the continuation at that answer; the old suffix need not
   even mention the questions now selected. *)
Theorem af_first_change:
  af_run step old s t u /\ af_split db t = (p,(q,a)::tail) ==>
    ?m k. af_run step db s p m /\ step m = INR (q,k) /\
      old q = SOME a /\ db q <> SOME a /\
      af_run step old (k a) tail u /\
      (db q = NONE ==> af_walk step db (LENGTH p + 1) s = (p,m)) /\
      (!b. db q = SOME b ==> af_run step db s (p ++ [(q,b)]) (k b))
Proof
  rpt strip_tac >>
  `t = p ++ ((q,a)::tail) /\ af_valid db p /\ db q <> SOME a`
    by (imp_res_tac af_split_spec >> gvs[]) >>
  `?m. af_run step old s p m /\ af_run step old m ((q,a)::tail) u`
    by metis_tac[af_run_append] >>
  `af_run step db s p m` by metis_tac[af_run_def] >>
  fs[af_run_cons] >>
  Cases_on `step m` >> fs[af_next_def] >>
  PairCases_on `y` >> gvs[] >>
  qexistsl_tac [`m`,`y1`] >> simp[] >> conj_tac
  >- (strip_tac >> `af_walk step db (LENGTH p) s = (p,m)` by metis_tac[af_walk_exact] >>
      `af_walk step db 1 m = ([],m)` by
        (once_rewrite_tac[arithmeticTheory.ONE] >> simp[af_walk_def,af_transition_def]) >>
      once_rewrite_tac[af_walk_add] >> simp[LET_THM]) >>
  rpt strip_tac >> simp[af_run_append] >> qexists_tac `m` >>
  simp[af_run_cons,af_run_def,af_control_def,af_next_def,af_valid_def] >>
  fs[af_run_def,af_valid_def]
QED
