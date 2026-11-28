Theory openClockDescent
Ancestors
  openImage frontierReplay alist list option pair sum

(* A name change can identify queries. Each old query interprets the same
   shared recipient answer using its own partial decoder. A missing decode
   is distinct from a decoded old answer that records an absent result. *)
Definition ocd_view_def:
  ocd_view name read db q = OPTION_BIND (db (name q)) (read q)
End

Definition ocd_fits_def:
  ocd_fits name read tape k b <=>
    EVERY (λ(q,a). name q <> k \/ read q b = SOME a) tape
End

Definition ocd_keys_def:
  ocd_keys name tape = nub (MAP (λ(q,a). name q) tape)
End

Theorem ocd_fit_at:
  ocd_fits name read tape k b <=>
  !q a. MEM (q,a) tape /\ name q = k ==> read q b = SOME a
Proof
  simp[ocd_fits_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem ocd_key_at:
  MEM k (ocd_keys name tape) <=> ?q a. MEM (q,a) tape /\ name q = k
Proof
  simp[ocd_keys_def,MEM_nub,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Theorem ocd_read_at:
  ocd_view name read db q = SOME a <=>
  ?b. db (name q) = SOME b /\ read q b = SOME a
Proof
  Cases_on `db (name q)` >> simp[ocd_view_def]
QED

(* Characterizes the entire space of replay cuts: one choice per reached
   recipient key, subject to every incident old observation. Unobserved
   recipient keys have no replay obligation. *)
Theorem ocd_valid_classes:
  af_valid (ocd_view name read db) tape <=>
  !k. MEM k (ocd_keys name tape) ==>
      ?b. db k = SOME b /\ ocd_fits name read tape k b
Proof
  simp[af_valid_mem,ocd_fit_at,ocd_key_at,ocd_read_at] >> metis_tac[SOME_11]
QED

Theorem ocd_shared_cut:
  (?db. af_valid (ocd_view name read db) tape) <=>
  !k. MEM k (ocd_keys name tape) ==> ?b. ocd_fits name read tape k b
Proof
  simp[ocd_valid_classes] >> eq_tac >- metis_tac[] >>
  strip_tac >> qexists_tac `λk. SOME (@b. ocd_fits name read tape k b)` >>
  simp[] >> metis_tac[SELECT_AX]
QED

Definition ocd_pick_def:
  ocd_pick name read offered tape k =
    FIND (ocd_fits name read tape k) (offered k)
End

(* The left injection names the first unsatisfiable key in traversal order.
   The right injection contains the finite database retained by the caller. *)
Definition ocd_rows_def:
  ocd_rows pick [] = INR [] /\
  ocd_rows pick (k::ks) =
    case pick k of NONE => INL k
    | SOME b => case ocd_rows pick ks of INL bad => INL bad
                | INR rows => INR ((k,b)::rows)
End

Definition ocd_solve_def:
  ocd_solve name read offered tape =
    ocd_rows (ocd_pick name read offered tape) (ocd_keys name tape)
End

Definition ocd_allowed_def:
  ocd_allowed name offered tape db <=>
    !k b. MEM k (ocd_keys name tape) /\ db k = SOME b ==> MEM b (offered k)
End

Triviality ocd_find_none:
  !xs. FIND p xs = NONE <=> !b. MEM b xs ==> ~p b
Proof
  Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality ocd_find_some:
  !xs b. FIND p xs = SOME b ==> MEM b xs /\ p b
Proof
  Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem ocd_rows_lookup:
  !ks rows. ocd_rows pick ks = INR rows ==>
    !k. ALOOKUP rows k = if MEM k ks then pick k else NONE
Proof
  Induct >> simp[ocd_rows_def] >> gen_tac >> Cases_on `pick h` >>
  simp[ocd_rows_def] >> Cases_on `ocd_rows pick ks` >> simp[] >>
  rw[ALOOKUP_def] >> metis_tac[]
QED

Theorem ocd_rows_has:
  !ks. (?rows. ocd_rows pick ks = INR rows) <=>
       !k. MEM k ks ==> ?b. pick k = SOME b
Proof
  Induct >> simp[ocd_rows_def] >> gen_tac >> Cases_on `pick h` >>
  simp[ocd_rows_def] >> Cases_on `ocd_rows pick ks` >> gvs[] >> metis_tac[NOT_NONE_SOME]
QED

Theorem ocd_rows_bad:
  !ks k. ocd_rows pick ks = INL k ==> MEM k ks /\ pick k = NONE
Proof
  Induct >> simp[ocd_rows_def] >> gen_tac >> Cases_on `pick h` >>
  simp[ocd_rows_def] >> Cases_on `ocd_rows pick ks` >> simp[] >> metis_tac[]
QED

Theorem ocd_solve_exact:
  (?rows. ocd_solve name read offered tape = INR rows) <=>
  !k. MEM k (ocd_keys name tape) ==>
      ?b. MEM b (offered k) /\ ocd_fits name read tape k b
Proof
  simp[ocd_solve_def,ocd_rows_has,ocd_pick_def] >>
  metis_tac[ocd_find_none,ocd_find_some,option_CASES,NOT_NONE_SOME]
QED

Theorem ocd_solve_sound:
  ocd_solve name read offered tape = INR rows ==>
  af_valid (ocd_view name read (ALOOKUP rows)) tape /\
  ocd_allowed name offered tape (ALOOKUP rows)
Proof
  rw[ocd_solve_def,ocd_valid_classes,ocd_allowed_def] >>
  imp_res_tac ocd_rows_lookup >>
  imp_res_tac (fst (EQ_IMP_RULE (SPEC_ALL ocd_rows_has))) >>
  fs[ocd_pick_def] >> metis_tac[ocd_find_some]
QED

Theorem ocd_solve_complete:
  af_valid (ocd_view name read db) tape /\ ocd_allowed name offered tape db ==>
  ?rows. ocd_solve name read offered tape = INR rows
Proof
  simp[ocd_solve_exact,ocd_valid_classes,ocd_allowed_def] >> metis_tac[]
QED

Theorem ocd_solve_refutes:
  ocd_solve name read offered tape = INL k ==>
  MEM k (ocd_keys name tape) /\
  !b. MEM b (offered k) ==> ?q a. MEM (q,a) tape /\ name q = k /\ read q b <> SOME a
Proof
  simp[ocd_solve_def] >> strip_tac >> imp_res_tac ocd_rows_bad >>
  fs[ocd_pick_def,ocd_find_none,ocd_fit_at] >> metis_tac[]
QED

Theorem ocd_operational_descent:
  af_run step src s tape rest ==>
  ((?rows. ocd_solve name read offered tape = INR rows) <=>
   ?db. ocd_allowed name offered tape db /\
        af_run step (ocd_view name read db) s tape rest)
Proof
  simp[af_run_def] >> strip_tac >> eq_tac >>
  metis_tac[ocd_solve_complete,ocd_solve_sound]
QED

Triviality ocd_row_domain:
  !ks rows. ocd_rows pick ks = INR rows ==> MAP FST rows = ks
Proof
  Induct >> simp[ocd_rows_def] >> gen_tac >> Cases_on `pick h` >>
  simp[ocd_rows_def] >> Cases_on `ocd_rows pick ks` >> simp[] >> metis_tac[]
QED

Theorem ocd_solve_domain:
  ocd_solve name read offered tape = INR rows ==>
  MAP FST rows = ocd_keys name tape /\ ALL_DISTINCT (MAP FST rows) /\
  (!k. ~MEM k (ocd_keys name tape) ==> ALOOKUP rows k = NONE)
Proof
  strip_tac >>
  `ocd_rows (ocd_pick name read offered tape) (ocd_keys name tape) = INR rows`
    by fs[ocd_solve_def] >>
  imp_res_tac ocd_row_domain >> imp_res_tac ocd_rows_lookup >>
  simp[ocd_keys_def] >> metis_tac[]
QED

(* The produced facts can carry clock marks. The actual table interpreter
   here produces two reads with the same value and opposite clock marks.
   Each event is liftable in isolation. No single recipient fact at their
   common address can explain the complete resident prefix. *)
Theorem ocd_mark_alias:
  let code = [OIAsk 10 [] 1; OIAsk 20 [] 2; OIStop 0 1 0];
      tape = [(10,5,F); (20,5,T)];
      rename = (λq:num. 0:num);
      read = (λ(q:num) (b:num # bool). SOME b);
      offered = (λk:num. [(5,F); (5,T)])
  in
  oi_run code code 0 [] tape [] 2 = (OIValue 2 5,tape) /\
  ocd_solve rename read offered [(10,5,F)] = INR [(0,5,F)] /\
  ocd_solve rename read offered [(20,5,T)] = INR [(0,5,T)] /\
  ocd_solve rename read offered tape = INL 0 /\
  ~(?db. af_valid (ocd_view rename read db) tape)
Proof
  simp[LET_THM] >> rpt conj_tac
  >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC >- EVAL_TAC >>
  gen_tac >> Cases_on `db 0` >> simp[af_valid_def,ocd_view_def] >> metis_tac[PAIR_EQ]
QED

(* Searching a composed view differs from greedily fixing the first
   intermediate database. Either intermediate bit would satisfy this old
   observation, but only the second bit is available beyond the relay. *)
Theorem ocd_greedy_relay:
  let name = (λk:num. k);
      old = [(0:num,7:num)];
      first = (λk:num. λb:bool. SOME (7:num));
      second = (λk:num. λb:num. SOME T);
      mid = (λk:num. [F;T]);
      raw = (λk:num. [9:num])
  in
  ocd_solve name first mid old = INR [(0,F)] /\
  ocd_solve name second raw [(0,F)] = INL 0 /\
  ocd_solve name (λq b. OPTION_BIND (second (name q) b) (first q)) raw old =
    INR [(0,9)]
Proof
  EVAL_TAC
QED

Theorem ocd_view_compose:
  ocd_view n1 d1 (ocd_view n2 d2 db) =
    ocd_view (λq. n2 (n1 q)) (λq b. OPTION_BIND (d2 (n1 q) b) (d1 q)) db
Proof
  rw[FUN_EQ_THM,ocd_view_def] >> Cases_on `db (n2 (n1 x))` >> simp[] >>
  BasicProvers.every_case_tac >> simp[]
QED

Triviality ocd_row_member:
  !ks rows. ocd_rows pick ks = INR rows ==>
    !k a. MEM (k,a) rows ==> pick k = SOME a
Proof
  Induct >> simp[ocd_rows_def] >> gen_tac >> Cases_on `pick h` >>
  simp[ocd_rows_def] >> Cases_on `ocd_rows pick ks` >> simp[] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Triviality ocd_archive_on:
  af_valid (ocd_view name read db) tape ==>
  ?rows. MAP FST rows = ocd_keys name tape /\
         af_valid (ocd_view name read (ALOOKUP rows)) tape /\ af_valid db rows
Proof
  strip_tac >>
  `!k. MEM k (ocd_keys name tape) ==> ?v. db k = SOME v`
    by metis_tac[ocd_valid_classes] >>
  `?rows. ocd_rows db (ocd_keys name tape) = INR rows` by metis_tac[ocd_rows_has] >>
  qexists_tac `rows` >>
  imp_res_tac ocd_rows_lookup >> imp_res_tac ocd_row_domain >>
  gvs[af_valid_mem,ocd_read_at] >>
  metis_tac[ocd_row_member,ocd_key_at]
QED

Triviality ocd_archive_back:
  af_valid (ocd_view name read (ALOOKUP rows)) tape /\ af_valid db rows ==>
  af_valid (ocd_view name read db) tape
Proof
  simp[af_valid_mem,ocd_read_at] >> metis_tac[ALOOKUP_MEM]
QED

Triviality ocd_key_domain:
  MEM k (ocd_keys name tape) <=>
  ?q. MEM q (MAP FST tape) /\ name q = k
Proof
  simp[ocd_key_at,MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Triviality ocd_relay_domain:
  MAP FST mid = ocd_keys n1 tape ==>
  (MEM k (ocd_keys n2 mid) <=> MEM k (ocd_keys (λq. n2 (n1 q)) tape))
Proof
  strip_tac >> simp[ocd_key_domain] >> metis_tac[]
QED

(* An intermediate clock may have several equally good preimages for an
   old answer. The relay must leave their choice open until the outer cut
   is known. All intervening facts named here belong to the reached scope. *)
Theorem ocd_relay_exact:
  (?rows. ocd_solve (λq. n2 (n1 q))
          (λq b. OPTION_BIND (d2 (n1 q) b) (d1 q)) offered tape = INR rows) <=>
  ?mid raw. MAP FST mid = ocd_keys n1 tape /\
            af_valid (ocd_view n1 d1 (ALOOKUP mid)) tape /\
            ocd_solve n2 d2 offered mid = INR raw
Proof
  eq_tac >> strip_tac
  >- (imp_res_tac ocd_solve_sound >>
      `af_valid (ocd_view n1 d1 (ocd_view n2 d2 (ALOOKUP rows))) tape`
        by metis_tac[ocd_view_compose] >>
      drule ocd_archive_on >> disch_then (qx_choose_then `mid` strip_assume_tac) >>
      `ocd_allowed n2 offered mid (ALOOKUP rows)`
        by (fs[ocd_allowed_def] >> metis_tac[ocd_relay_domain]) >>
      metis_tac[ocd_solve_complete]) >>
  imp_res_tac ocd_solve_sound >>
  `af_valid (ocd_view n1 d1 (ocd_view n2 d2 (ALOOKUP raw))) tape` by
    metis_tac[ocd_archive_back] >>
  `ocd_allowed (λq. n2 (n1 q)) offered tape (ALOOKUP raw)`
    by (fs[ocd_allowed_def] >> metis_tac[ocd_relay_domain]) >>
  metis_tac[ocd_view_compose,ocd_solve_complete]
QED
