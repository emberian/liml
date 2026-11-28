Theory dependentCoordinateFiber
Ancestors
  dependentCoordinateProgram alist list rich_list pair option arithmetic

(* An empty archive has an empty inverse image. A chart packet names at least
   one actual observation; the pure filter below also acts on an empty list. *)
Definition dc_chart_ok_def:
  dc_chart_ok (domain:num list) (channels:(num # dcp_term) list) (observed:(num # num) list) <=>
    ALL_DISTINCT domain /\ ALL_DISTINCT (MAP FST channels) /\
    ALL_DISTINCT (MAP FST observed) /\ ~NULL observed /\
    EVERY (\q. MEM (FST q) (MAP FST channels)) observed
End

Definition dc_read_def:
  dc_read ctx x channels name =
    case ALOOKUP channels name of NONE => NONE | SOME p => dcp_eval p (ctx x)
End

(* A reported number requires a defined result. Missing channel data and a
   failed partial program both yield NONE, which never matches a number. *)
Definition dc_candidates_def:
  dc_candidates ctx (domain:num list) channels observed =
    FILTER (\x. EVERY (\q. dc_read ctx x channels (FST q) = SOME (SND q)) observed) domain
End

(* A channel varies exactly when something differs from the first survivor.
   NONE versus SOME n is observable; a channel undefined everywhere is silent. *)
Definition dc_splits_def:
  dc_splits ctx [] p = F /\
  dc_splits ctx (h::t) p = EXISTS (\x. dcp_eval p (ctx x) <> dcp_eval p (ctx h)) t
End

Definition dc_discriminators_def:
  dc_discriminators ctx (live:num list) channels observed =
    MAP FST (FILTER (\ch. ~MEM (FST ch) (MAP FST observed) /\
                          dc_splits ctx live (SND ch)) channels)
End

Theorem dc_candidate_exact:
  MEM x (dc_candidates ctx domain channels observed) <=>
  MEM x domain /\ !n v. MEM (n,v) observed ==> dc_read ctx x channels n = SOME v
Proof simp[dc_candidates_def,MEM_FILTER,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem dc_empty_observations[simp]:
  dc_candidates ctx domain channels [] = domain
Proof simp[dc_candidates_def,FILTER_EQ_ID]
QED

Theorem dc_candidate_distinct:
  ALL_DISTINCT domain ==> ALL_DISTINCT (dc_candidates ctx domain channels observed)
Proof simp[dc_candidates_def,FILTER_ALL_DISTINCT]
QED

Triviality dcf_unique_list:
  ALL_DISTINCT xs ==> (xs = [x] <=> MEM x xs /\ !y. MEM y xs ==> y = x)
Proof Cases_on `xs` >> simp[] >> Cases_on `t` >> simp[] >> metis_tac[]
QED

Theorem dc_candidate_singleton:
  ALL_DISTINCT domain ==>
  (dc_candidates ctx domain channels observed = [x] <=>
   MEM x (dc_candidates ctx domain channels observed) /\
   !y. MEM y (dc_candidates ctx domain channels observed) ==> y = x)
Proof metis_tac[dc_candidate_distinct,dcf_unique_list]
QED

Theorem dc_empty_fiber:
  dc_candidates ctx domain channels observed = [] <=>
  !x. MEM x domain ==> ?n v. MEM (n,v) observed /\ dc_read ctx x channels n <> SOME v
Proof simp[dc_candidates_def,FILTER_EQ_NIL,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem dc_candidates_compose:
  dc_candidates ctx domain channels (first ++ more) =
  dc_candidates ctx (dc_candidates ctx domain channels first) channels more
Proof simp[dc_candidates_def,FILTER_FILTER,CONJ_COMM]
QED

Theorem dc_candidate_intersection:
  MEM x (dc_candidates ctx domain channels (first ++ more)) <=>
  MEM x (dc_candidates ctx domain channels first) /\ MEM x (dc_candidates ctx domain channels more)
Proof simp[dc_candidate_exact] >> metis_tac[]
QED

Theorem dc_splits_exact:
  dc_splits ctx live p <=>
  ?x y. MEM x live /\ MEM y live /\ dcp_eval p (ctx x) <> dcp_eval p (ctx y)
Proof Cases_on `live` >> simp[dc_splits_def,EXISTS_MEM] >> metis_tac[]
QED

Theorem dc_discriminator_exact:
  MEM n (dc_discriminators ctx live channels observed) <=>
  ~MEM n (MAP FST observed) /\ ?p. MEM (n,p) channels /\ dc_splits ctx live p
Proof simp[dc_discriminators_def,MEM_MAP,EXISTS_PROD,MEM_FILTER] >> metis_tac[]
QED

Theorem dc_read_declared:
  ALL_DISTINCT (MAP FST channels) /\ MEM (n,p) channels ==>
  dc_read ctx x channels n = dcp_eval p (ctx x)
Proof
  strip_tac >> `ALOOKUP channels n = SOME p` by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  simp[dc_read_def]
QED

Theorem dc_no_discriminator:
  dc_discriminators ctx live channels observed = [] <=>
  !n p x y. MEM (n,p) channels /\ ~MEM n (MAP FST observed) /\ MEM x live /\ MEM y live ==>
            dcp_eval p (ctx x) = dcp_eval p (ctx y)
Proof simp[dc_discriminators_def,FILTER_EQ_NIL,EVERY_MEM,FORALL_PROD,dc_splits_exact] >> metis_tac[]
QED

(* Each proposed coordinate excludes at least one surviving old reply for
   every numeric answer; a value actually read from a survivor keeps it. *)
Theorem dc_discriminator_progress:
  ALL_DISTINCT (MAP FST channels) /\ MEM n (dc_discriminators ctx live channels observed) ==>
  LENGTH (dc_candidates ctx live channels [(n,v)]) < LENGTH live
Proof
  strip_tac >> fs[dc_discriminator_exact,dc_splits_exact] >>
  simp[dc_candidates_def] >> irule LENGTH_FILTER_LESS >>
  simp[EXISTS_MEM] >> metis_tac[dc_read_declared]
QED

Theorem dc_defined_reply_progress:
  ALL_DISTINCT (MAP FST channels) /\ MEM n (dc_discriminators ctx live channels observed) ==>
  ?v x. MEM x (dc_candidates ctx live channels [(n,v)]) /\
        LENGTH (dc_candidates ctx live channels [(n,v)]) < LENGTH live
Proof
  strip_tac >> `?p x y. MEM (n,p) channels /\ MEM x live /\ MEM y live /\
                       dcp_eval p (ctx x) <> dcp_eval p (ctx y)`
    by metis_tac[dc_discriminator_exact,dc_splits_exact] >>
  `?v x. MEM x live /\ dc_read ctx x channels n = SOME v`
    by metis_tac[dc_read_declared,option_CASES] >>
  metis_tac[dc_candidate_exact,MEM,PAIR_EQ,dc_discriminator_progress]
QED

(* Absence of a discriminator at an actual fiber is absolute for this chart.
   Observed names are constant by construction; undeclared names yield NONE. *)
Theorem dc_exhausted_signatures:
  ALL_DISTINCT (MAP FST channels) /\
  dc_discriminators ctx (dc_candidates ctx domain channels observed) channels observed = [] /\
  MEM x (dc_candidates ctx domain channels observed) /\ MEM y (dc_candidates ctx domain channels observed) ==>
  !n. dc_read ctx x channels n = dc_read ctx y channels n
Proof
  simp[dc_no_discriminator] >> strip_tac >> gen_tac >>
  Cases_on `MEM n (MAP FST observed)`
  >- (fs[MEM_MAP,EXISTS_PROD] >> metis_tac[dc_candidate_exact]) >>
  Cases_on `ALOOKUP channels n` >> fs[dc_read_def] >> metis_tac[ALOOKUP_MEM]
QED

Triviality dcf_constant_filter:
  (!x y. MEM x xs /\ MEM y xs ==> (P x <=> P y)) ==>
  FILTER P xs = xs \/ FILTER P xs = []
Proof simp[FILTER_EQ_ID,FILTER_EQ_NIL,EVERY_MEM] >> metis_tac[]
QED

Theorem dc_exhausted_future:
  ALL_DISTINCT (MAP FST channels) /\
  dc_discriminators ctx (dc_candidates ctx domain channels observed) channels observed = [] ==>
  dc_candidates ctx domain channels (observed ++ more) = dc_candidates ctx domain channels observed \/
  dc_candidates ctx domain channels (observed ++ more) = []
Proof
  strip_tac >> simp[dc_candidates_compose] >>
  qabbrev_tac `live = dc_candidates ctx domain channels observed` >>
  `!x y n. MEM x live /\ MEM y live ==> dc_read ctx x channels n = dc_read ctx y channels n`
    by (qunabbrev_tac `live` >> metis_tac[dc_exhausted_signatures]) >>
  simp[dc_candidates_def] >> irule dcf_constant_filter >> simp[EVERY_MEM] >> metis_tac[]
QED
