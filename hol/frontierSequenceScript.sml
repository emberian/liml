Theory frontierSequence
Ancestors
  frontierReplay list sum pair option pred_set

(* A continuation can inspect the first machine's final state as well as
   its returned value. It selects the complete initial state of the second
   machine, including its private lexical environment. No tape event is spent
   in entering the second machine. Either control may be cyclic. *)
Definition afs_right_def:
  afs_right right u =
    case right u of INL z => INL z
    | INR (key,k) => INR (key,λa. INR (k a))
End

Definition afs_bind_def:
  afs_bind left enter right (INL s) =
    (case left s of INL v => afs_right right (enter s v)
     | INR (key,k) => INR (key,λa. INL (k a))) /\
  afs_bind left enter right (INR u) = afs_right right u
End

Definition afs_finish_def:
  afs_finish step db s t v <=>
    ?u. af_run step db s t u /\ step u = INL v
End

Theorem afs_nil[simp]:
  af_run step db s [] u <=> u = s
Proof
  simp[af_run_def,af_control_def,af_valid_def,EQ_SYM_EQ]
QED

Theorem afs_finish_nil[simp]:
  afs_finish step db s [] v <=> step s = INL v
Proof
  simp[afs_finish_def]
QED

Theorem afs_finish_cons:
  afs_finish step db s ((q,a)::t) z <=>
  ?m. af_next step s q a = SOME m /\ db q = SOME a /\ afs_finish step db m t z
Proof
  simp[afs_finish_def,af_run_cons] >> metis_tac[]
QED

Theorem afs_right_next:
  af_next (afs_bind l enter r) (INR u) q a =
    OPTION_MAP INR (af_next r u q a)
Proof
  simp[af_next_def,afs_bind_def,afs_right_def] >>
  Cases_on `r u` >> simp[] >> PairCases_on `y` >> rw[]
QED

Theorem afs_finish_right:
  !t u z. afs_finish (afs_bind l enter r) db (INR u) t z <=>
          afs_finish r db u t z
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `r u` >> simp[afs_bind_def,afs_right_def] >>
      PairCases_on `y` >> simp[]) >>
  rpt gen_tac >> PairCases_on `h` >>
  simp[afs_finish_cons,afs_right_next] >>
  Cases_on `af_next r u h0 h1` >> simp[]
QED

Theorem afs_finish_ext:
  step s = step s' ==> (afs_finish step db s t v <=> afs_finish step db s' t v)
Proof
  strip_tac >> Cases_on `t` >> simp[] >>
  PairCases_on `h` >> simp[afs_finish_cons,af_next_def]
QED

Theorem afs_handoff:
  l s = INL v ==>
  (afs_finish (afs_bind l enter r) db (INL s) t z <=>
   afs_finish r db (enter s v) t z)
Proof
  strip_tac >>
  `afs_bind l enter r (INL s) = afs_bind l enter r (INR (enter s v))`
    by simp[afs_bind_def] >>
  metis_tac[afs_finish_ext,afs_finish_right]
QED

(* The first half runs to its own chosen boundary regardless of what the
   second machine may ask there. The tagged state retains the first halt
   until an actual read in the continuation consumes the next tape cell. *)
Theorem afs_first_prefix:
  !t s m. af_run l db s t m ==>
    af_run (afs_bind l enter r) db (INL s) t (INL m)
Proof
  Induct >- simp[] >>
  rpt gen_tac >> PairCases_on `h` >> rw[af_run_cons] >>
  qexists_tac `INL v` >> simp[] >>
  fs[af_next_def] >> Cases_on `l s` >> fs[] >>
  PairCases_on `y` >> fs[] >> Cases_on `y0 = h0` >>
  gvs[afs_bind_def,af_next_def]
QED

Theorem afs_handoff_suffix:
  af_run l db s front mid /\ l mid = INL v /\
  afs_finish r db (enter mid v) tail z ==>
  afs_finish (afs_bind l enter r) db (INL s) (front ++ tail) z
Proof
  rpt strip_tac >>
  metis_tac[afs_finish_def,afs_handoff,afs_first_prefix,af_run_append]
QED

Theorem afs_finish_split:
  !t s z. afs_finish (afs_bind l enter r) db (INL s) t z ==>
   ?front mid v tail. t = front ++ tail /\ af_run l db s front mid /\
     l mid = INL v /\ afs_finish r db (enter mid v) tail z
Proof
  Induct
  >- (rpt gen_tac >> Cases_on `l s`
      >- (Cases_on `r (enter s x)` >> simp[afs_bind_def,afs_right_def] >>
          PairCases_on `y` >> simp[])
      >> PairCases_on `y` >> simp[afs_bind_def]) >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `l s`
  >- (rw[] >> map_every qexists_tac [`[]`,`s`,`x`,`(h0,h1)::t`] >>
      metis_tac[afs_handoff,afs_nil,APPEND]) >>
  PairCases_on `y` >> simp[afs_finish_cons,af_next_def,afs_bind_def] >>
  Cases_on `y0 = h0` >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  map_every qexists_tac [`(h0,h1)::front`,`mid`,`v`,`tail`] >>
  simp[af_run_cons,af_next_def]
QED

(* Read up to the first halt, consuming only questions asked on this branch.
   The unconsumed suffix belongs to the successor resident. *)
Definition afs_parse_def:
  afs_parse step s [] = (case step s of INL v => SOME ([],s,v) | INR req => NONE) /\
  afs_parse step s ((q,a)::t) =
    case step s of INL v => SOME ((q,a)::t,s,v)
    | INR (key,k) => if key = q then afs_parse step (k a) t else NONE
End

Theorem afs_parse_prefix:
  !t s u. af_run l db s t u ==> !v tail. l u = INL v ==>
     afs_parse l s (t ++ tail) = SOME (tail,u,v)
Proof
  Induct
  >- (rw[] >> Cases_on `tail` >> simp[afs_parse_def] >>
      PairCases_on `h` >> simp[afs_parse_def]) >>
  rpt gen_tac >> PairCases_on `h` >> rw[af_run_cons] >>
  Cases_on `l s` >> fs[af_next_def] >> PairCases_on `y` >>
  Cases_on `y0 = h0` >> gvs[afs_parse_def] >> metis_tac[]
QED

Definition afs_decomposition_def:
  afs_decomposition l enter r db s tape z (front,mid,v,tail) <=>
    tape = front ++ tail /\ af_run l db s front mid /\ l mid = INL v /\
    afs_finish r db (enter mid v) tail z
End

Theorem afs_unique_split:
  afs_finish (afs_bind l enter r) db (INL s) t z <=>
    ?!cut. afs_decomposition l enter r db s t z cut
Proof
  simp[EXISTS_UNIQUE_THM,EXISTS_PROD,FORALL_PROD,afs_decomposition_def] >>
  metis_tac[afs_handoff_suffix,afs_finish_split,afs_parse_prefix,
            SOME_11,PAIR_EQ,APPEND_11]
QED

Theorem afs_resume_support:
  afs_decomposition l enter r db s t z (front,mid,v,tail) ==>
    (afs_decomposition l enter r other s t z (front,mid,v,tail) <=>
     !q. q IN af_reads front UNION af_reads tail ==> other q = db q)
Proof
  simp[afs_decomposition_def,afs_finish_def] >> rpt strip_tac >>
  metis_tac[af_regraft,af_run_def,SOME_11]
QED

Theorem afs_valid_agreement[local]:
  af_valid db t ==>
   (af_valid other t <=> !q. q IN af_reads t ==> other q = db q)
Proof
  simp[af_valid_mem,af_read_mem] >> metis_tac[SOME_11]
QED

Theorem afs_finish_at[local]:
  afs_finish step db s t z ==>
  (afs_finish step other s t z <=> af_valid other t)
Proof
  simp[afs_finish_def,af_run_def] >> metis_tac[]
QED

(* Each half may have been recorded against a different database, and the
   second database is consulted only by the continuation actually selected.
   The whole tape can be enacted at a new cut precisely on this condition. *)
Theorem afs_two_cut_fusion:
  af_run l db1 s front mid /\ l mid = INL v /\ afs_finish r db2 (enter mid v) tail z ==>
   (afs_finish (afs_bind l enter r) other (INL s) (front ++ tail) z <=>
     (!q. q IN af_reads front ==> other q = db1 q) /\
     (!q. q IN af_reads tail ==> other q = db2 q))
Proof
  strip_tac >>
  `af_valid db1 front` by fs[af_run_def] >>
  `af_valid db2 tail` by fs[afs_finish_def,af_run_def] >>
  eq_tac
  >- (strip_tac >>
      `af_valid other (front ++ tail)` by fs[afs_finish_def,af_run_def] >>
      `af_valid other front /\ af_valid other tail` by fs[af_valid_def] >>
      metis_tac[afs_valid_agreement]) >>
  strip_tac >>
  `af_run l other s front mid` by metis_tac[af_regraft] >>
  `af_valid other tail` by metis_tac[afs_valid_agreement] >>
  `afs_finish r other (enter mid v) tail z` by metis_tac[afs_finish_at] >>
  metis_tac[afs_handoff_suffix]
QED

Theorem afs_joint_realization:
  af_run l db1 s front mid /\ l mid = INL v /\ afs_finish r db2 (enter mid v) tail z ==>
   ((?other. afs_finish (afs_bind l enter r) other (INL s) (front ++ tail) z) <=>
    !q. q IN af_reads front INTER af_reads tail ==> db1 q = db2 q)
Proof
  strip_tac >> eq_tac
  >- (simp[] >> metis_tac[afs_two_cut_fusion]) >>
  simp[] >> strip_tac >>
  qexists_tac `λq. if q IN af_reads front then db1 q else db2 q` >>
  drule_all afs_two_cut_fusion >> disch_then (fn th => REWRITE_TAC[th]) >>
  simp[] >> metis_tac[]
QED

(* Express value-directed sequencing by the fundamental state-directed bind.
   The first value may itself include an exported lexical environment. *)
Definition afs_then_def:
  afs_then l k r = afs_bind l (λs v. k v) r
End

Theorem afs_then_finish:
  afs_finish (afs_then l k r) db (INL s) t z <=>
   ?xs v ys. t = xs ++ ys /\ afs_finish l db s xs v /\ afs_finish r db (k v) ys z
Proof
  simp[afs_then_def] >> eq_tac
  >- (strip_tac >> drule afs_finish_split >> simp[] >> strip_tac >>
      map_every qexists_tac [`front`,`v`,`tail`] >> simp[] >>
      fs[afs_finish_def] >> metis_tac[]) >>
  strip_tac >> gvs[] >>
  qpat_x_assum `afs_finish l _ _ _ _` (strip_assume_tac o REWRITE_RULE[afs_finish_def]) >>
  irule afs_handoff_suffix >> simp[] >> metis_tac[]
QED

Theorem afs_associative:
  afs_finish (afs_then (afs_then l k r) j last) db (INL (INL s)) t z <=>
  afs_finish (afs_then l (λv. INL (k v)) (afs_then r j last)) db (INL s) t z
Proof
  simp[afs_then_finish] >> metis_tac[APPEND_ASSOC]
QED

Theorem afs_control_right:
  !t u. af_control (afs_bind l enter r) (INR u) t = OPTION_MAP INR (af_control r u t)
Proof
  Induct >- simp[af_control_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[af_control_def,afs_right_next] >>
  Cases_on `af_next r u h0 h1` >> simp[]
QED

Theorem afs_right_prefix:
  af_run (afs_bind l enter r) db (INR s) t u <=>
  ?v. u = INR v /\ af_run r db s t v
Proof
  simp[af_run_def,afs_control_right] >> Cases_on `af_control r s t` >> simp[] >>
  metis_tac[]
QED

Theorem afs_enter_read:
  l s = INL v ==>
  (af_run (afs_bind l enter r) db (INL s) ((q,a)::tail) u <=>
   ?m. u = INR m /\ af_run r db (enter s v) ((q,a)::tail) m)
Proof
  strip_tac >>
  `af_next (afs_bind l enter r) (INL s) q a =
    af_next (afs_bind l enter r) (INR (enter s v)) q a`
     by simp[af_next_def,afs_bind_def] >>
  metis_tac[af_run_cons,afs_right_prefix]
QED

Theorem afs_left_prefix:
  !t s m. af_run (afs_bind l enter r) db (INL s) t (INL m) <=>
    af_run l db s t m
Proof
  Induct >- simp[] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `l s`
  >- (`~af_run (afs_bind l enter r) db (INL s) ((h0,h1)::t) (INL m)`
        by metis_tac[afs_enter_read,INR_neq_INL] >>
      simp[af_run_cons,af_next_def]) >>
  PairCases_on `y` >> simp[af_run_cons,af_next_def,afs_bind_def] >>
  Cases_on `y0 = h0` >> simp[]
QED

(* For every prefix, the saved tag determines which phase has suspended.
   A snapshot taken exactly on the handoff still contains the first terminal
   state and result. One read in the continuation changes the saved tag. *)
Theorem afs_crossed_handoff:
  !t s u. af_run (afs_bind l enter r) db (INL s) t (INR u) <=>
    ?front mid v tail. t = front ++ tail /\ tail <> [] /\
      af_run l db s front mid /\ l mid = INL v /\
      af_run r db (enter mid v) tail u
Proof
  rpt gen_tac >> reverse eq_tac
  >- (rpt strip_tac >> gvs[] >> Cases_on `tail` >> fs[] >> PairCases_on `h` >>
      simp[af_run_append] >> qexists_tac `INL mid` >>
      conj_tac >- metis_tac[afs_first_prefix] >>
      metis_tac[afs_enter_read]) >>
  map_every qid_spec_tac [`u`,`s`,`t`] >> Induct >- simp[] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `l s`
  >- (strip_tac >> map_every qexists_tac [`[]`,`s`,`x`,`(h0,h1)::t`] >>
      simp[] >> metis_tac[afs_enter_read,INR_11]) >>
  PairCases_on `y` >> simp[af_run_cons,af_next_def,afs_bind_def] >>
  Cases_on `y0 = h0` >> simp[] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  map_every qexists_tac [`(h0,h1)::front`,`mid`,`v`,`tail`] >>
  simp[af_run_cons,af_next_def]
QED
