Theory derivedQueryRepair
Ancestors
  frontierReplay frontierCheckpoint frontierObservation arithmetic list option pair sum

(* A receiver admits each stored control edge under its own source before
   reusing it. Database evidence is checked separately at the consuming cut. *)
Definition dq_links_def:
  (dq_links step s [] <=> T) /\
  (dq_links step s ((q,a,v)::cs) <=>
    af_next step s q a = SOME v /\ dq_links step v cs)
End

Definition dq_rows_def:
  dq_rows (cs:('q # 'a # 's) list) = MAP (λ(q,a,v). (q,a)) cs
End

(* Scan receipts without executing their method. The first unpaid or
   changed observation reopens *that* continuation, with the budget left.
   We do not query cells in an obsolete suffix. *)
Definition dq_plan_def:
  dq_plan db s 0 cs = ([],s,0) /\
  dq_plan db s (SUC n) [] = ([],s,SUC n) /\
  dq_plan db s (SUC n) ((q,a,v)::cs) =
    if db q = SOME a then
      let (p,x,k) = dq_plan db v n cs in ((q,a)::p,x,k)
    else ([],s,SUC n)
End

Definition dq_repair_def:
  dq_repair step db s n cs =
    let (prior,v,k) = dq_plan db s n cs;
        (tail,u) = af_walk step db k v
    in (prior ++ tail,u)
End

Theorem dq_plan_budget:
  !n cs s p v k. dq_plan db s n cs = (p,v,k) ==> LENGTH p + k = n
Proof
  Induct >> Cases_on `cs` >> simp[dq_plan_def] >>
  PairCases_on `h` >> rw[dq_plan_def] >> pairarg_tac >> gvs[] >>
  first_x_assum drule >> simp[]
QED

Triviality dq_split_head:
  FST (af_split db ((q,a)::t)) =
    if db q = SOME a then (q,a)::FST (af_split db t) else []
Proof Cases_on `af_split db t` >> Cases_on `db q = SOME a` >> simp[af_split_def]
QED

Triviality dq_rows_cons[simp]:
  dq_rows ((q,a,v)::cs) = (q,a)::dq_rows cs
Proof simp[dq_rows_def]
QED

Theorem dq_plan_longest:
  !n cs s p v k. dq_plan db s n cs = (p,v,k) ==>
    FST (af_split db (TAKE n (dq_rows cs))) = p
Proof
  Induct >- simp[dq_plan_def,af_split_def] >>
  Cases_on `cs` >- simp[dq_plan_def,dq_rows_def,af_split_def] >>
  PairCases_on `h` >> Cases_on `db h0 = SOME h1` >>
  simp[dq_plan_def,dq_split_head] >> pairarg_tac >> gvs[] >> metis_tac[]
QED

Triviality dq_run_empty[simp]:
  af_run step db s [] x <=> s = x
Proof simp[af_run_def,af_control_def,af_valid_def]
QED

Theorem dq_plan_control:
  !n cs s p v k. dq_links step s cs /\ dq_plan db s n cs = (p,v,k) ==>
    af_run step db s p v
Proof
  Induct >- simp[dq_plan_def] >>
  Cases_on `cs` >- simp[dq_plan_def] >>
  PairCases_on `h` >> Cases_on `db h0 = SOME h1` >>
  simp[dq_links_def,dq_plan_def] >> pairarg_tac >> gvs[] >>
  metis_tac[af_run_cons]
QED

Theorem dq_repair_fresh:
  dq_links step s cs ==> dq_repair step db s n cs = af_walk step db n s
Proof
  strip_tac >> Cases_on `dq_plan db s n cs` >> PairCases_on `r` >>
  `LENGTH q + r1 = n /\ af_run step db s q r0` by
    metis_tac[dq_plan_budget,dq_plan_control] >>
  `af_walk step db (LENGTH q) s = (q,r0)` by metis_tac[af_walk_exact] >>
  Cases_on `af_walk step db r1 r0` >>
  `af_walk step db (LENGTH q + r1) s = (q ++ q',r)` by
    (once_rewrite_tac[af_walk_add] >> simp[]) >>
  gvs[dq_repair_def]
QED

(* Expose exactly the chosen interface. A proof-sensitive projection may
   inspect the complete ordered primitive tape and the method's return. *)
Definition dq_expose_def:
  dq_expose project step (t,u) =
    case step u of INL v => SOME (project t v) | INR req => NONE
End

Definition dq_fresh_def:
  dq_fresh step entry project budget db q =
    dq_expose (project q) (step q)
              (af_walk (step q) db (budget q) (entry q))
End

Definition dq_layer_def:
  dq_layer step entry project budget cache db q =
    dq_expose (project q) (step q)
              (dq_repair (step q) db (entry q) (budget q) (cache q))
End

Theorem dq_layer_refines:
  (!q. dq_links (step q) (entry q) (cache q)) ==>
  dq_layer step entry project budget cache db =
  dq_fresh step entry project budget db
Proof
  rw[FUN_EQ_THM,dq_layer_def,dq_fresh_def] >> simp[dq_repair_fresh]
QED

(* A changed inner derivation matters exactly when the outer request names
   an observation that changes. The new certificate may follow a wholly
   different branch to produce the same observation. *)
Theorem dq_outer_stable:
  (!q. dq_links (step q) (entry q) (cache q)) /\
  af_run client old start tape stop ==>
  (af_run client (dq_layer step entry project budget cache db) start tape stop <=>
   !q a. MEM (q,a) tape ==> dq_fresh step entry project budget db q = SOME a)
Proof
  strip_tac >>
  fs[af_run_def] >> simp[af_valid_mem,dq_layer_def,dq_fresh_def,dq_repair_fresh]
QED

(* Compose two independently repaired queries. Returning from a producer
   costs no fresh caller execution on an unchanged admitted prefix. *)
Theorem dq_compose:
  (!q. dq_links (step q) (entry q) (cache q)) /\ dq_links client start cells ==>
  dq_repair client (dq_layer step entry project budget cache db) start n cells =
  af_walk client (dq_fresh step entry project budget db) n start
Proof
  simp[dq_repair_fresh,dq_layer_refines]
QED

Theorem dq_walk_bound:
  !n s. LENGTH (FST (af_walk step db n s)) <= n
Proof
  Induct >- simp[af_walk_def] >>
  gen_tac >> Cases_on `af_transition step db s` >- simp[af_walk_def] >>
  PairCases_on `x` >> simp[af_walk_def] >>
  Cases_on `af_walk step db n x2` >> first_x_assum (qspec_then `x2` mp_tac) >> simp[]
QED

Triviality dq_walk_return:
  step u = INL a ==> !n. af_walk step db n u = ([],u)
Proof strip_tac >> Cases >> simp[af_walk_def,af_transition_def]
QED

Theorem dq_terminal_walk:
  fo_terminal step db s t a /\ LENGTH t <= n ==>
    ?u. af_walk step db n s = (t,u) /\ step u = INL a
Proof
  rw[fo_terminal_run] >> qexists_tac `u` >>
  `af_walk step db (LENGTH t) s = (t,u)` by metis_tac[af_walk_exact] >>
  `?k. n = LENGTH t + k` by (qexists_tac `n - LENGTH t` >> decide_tac) >>
  pop_assum SUBST_ALL_TAC >> once_rewrite_tac[af_walk_add] >> simp[dq_walk_return]
QED

(* A successful bounded refresh has exactly the observable meaning of a
   complete (possibly cyclic) producer with a certificate in that bound. *)
Theorem dq_layer_observation:
  dq_links (step q) (entry q) (cache q) ==>
  (dq_layer step entry project budget cache db q = SOME y <=>
   ?t a. fo_terminal (step q) db (entry q) t a /\ LENGTH t <= budget q /\
         project q t a = y)
Proof
  strip_tac >> simp[dq_layer_def,dq_repair_fresh] >>
  Cases_on `af_walk (step q) db (budget q) (entry q)` >>
  simp[dq_expose_def] >>
  `LENGTH q' <= budget q` by metis_tac[dq_walk_bound,FST] >>
  Cases_on `step q r` >> simp[] >>
  metis_tac[dq_terminal_walk,fo_terminal_run,af_walk_sound,PAIR_EQ,INL_11,sum_distinct]
QED

(* At a known cut, the receiver only needs admission for producer programs
   the caller actually reached. Unmentioned charts may be unavailable. *)
Theorem dq_outer_local:
  af_run client old start tape stop /\
  (!q a. MEM (q,a) tape ==> dq_links (step q) (entry q) (cache q)) ==>
  (af_run client (dq_layer step entry project budget cache db) start tape stop <=>
   !q a. MEM (q,a) tape ==> dq_fresh step entry project budget db q = SOME a)
Proof
  rw[af_run_def,af_valid_mem] >>
  metis_tac[dq_layer_def,dq_fresh_def,dq_repair_fresh]
QED

(* Rerouting is driven by a changed public answer. An inner-only change
   that leaves that answer fixed was already consumed in the reused prefix. *)
Theorem dq_first_public_change:
  af_run client old start tape stop /\
  af_split (dq_fresh step entry project budget db) tape = (p,(q,a)::rest) ==>
  ?mid resume.
    af_run client (dq_fresh step entry project budget db) start p mid /\
    client mid = INR (q,resume) /\ old q = SOME a /\
    dq_fresh step entry project budget db q <> SOME a /\
    af_run client old (resume a) rest stop /\
    (!b. dq_fresh step entry project budget db q = SOME b ==>
         af_run client (dq_fresh step entry project budget db) start
                       (p ++ [(q,b)]) (resume b))
Proof
  strip_tac >> drule_all af_first_change >> strip_tac >>
  qexistsl_tac [`m`,`k`] >> simp[]
QED
