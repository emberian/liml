Theory fiberQuantifierSequential
Ancestors fiberQuantifier fiberQuantifierEvidence list option pair pred_set arithmetic

Triviality fqs_push_value:
  fq_push e result = (tr,FQValue b) <=>
    ?tail. tr = e::tail /\ result = (tail,FQValue b)
Proof Cases_on `result` >> Cases_on `tr` >> simp[fq_push_def] >> metis_tac[]
QED

(* A successful guard has matched its expected row on both runs. Only
   property branch choices require an agreement hypothesis. Neither permit
   function needs to tell the resident explicitly that any key is absent. *)
Theorem fqs_overlap:
  (!x. ga (FQProperty x) /\ gb (FQProperty x) ==> pa x = pb x) ==>
  !tree ta tb a b.
    fq_exec ga ra pa tree = (ta,FQValue a) /\
    fq_exec gb rb pb tree = (tb,FQValue b) ==>
    ta = tb /\ a = b /\
    fq_exec (λe. ga e /\ gb e) ra pa tree = (ta,FQValue a)
Proof
  strip_tac >> Induct >> rpt gen_tac
  >- (simp[fq_exec_def] >> metis_tac[])
  >- (Cases_on `ga (FQRow s n)` >> Cases_on `gb (FQRow s n)` >>
      Cases_on `ra s n = o'` >> Cases_on `rb s n = o'` >>
      simp[fq_exec_def,LET_THM,fqs_push_value] >> metis_tac[]) >>
  Cases_on `ga (FQProperty n)` >> Cases_on `gb (FQProperty n)` >>
  simp[fq_exec_def,LET_THM,fqs_push_value] >>
  `pa n = pb n` by metis_tac[] >>
  Cases_on `pb n` >> gvs[] >> metis_tac[]
QED

Definition fqs_compatible_def:
  fqs_compatible (p:num -> bool option) q <=>
    !x u v. p x = SOME u /\ q x = SOME v ==> u = v
End

Definition fqs_meet_def:
  fqs_meet (p:num -> bool option) q x = if IS_SOME (q x) then p x else NONE
End

Definition fqs_gate_def:
  fqs_gate p (FQRow s i) = T /\
  fqs_gate (p:num -> bool option) (FQProperty x) = IS_SOME (p x)
End

Definition fqs_partial_def:
  fqs_partial read p tree = fq_exec (fqs_gate p) read (fqev_fill F p) tree
End

Theorem fqs_meet_gate:
  fqs_gate (fqs_meet p q) = (λe. fqs_gate p e /\ fqs_gate q e)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[fqs_gate_def,fqs_meet_def] >>
  rw[] >> fs[]
QED

Theorem fqs_meet_common:
  fqs_compatible p q ==>
    (fqs_meet p q x = SOME b <=> p x = SOME b /\ q x = SOME b)
Proof
  Cases_on `p x` >> Cases_on `q x` >> simp[fqs_meet_def,fqs_compatible_def] >>
  metis_tac[SOME_11]
QED

Triviality fqs_cong:
  (!x. ok (FQProperty x) ==> p x = q x) ==>
  !tree. fq_exec ok read p tree = fq_exec ok read q tree
Proof
  strip_tac >> Induct >> simp[fq_exec_def,LET_THM] >>
  rpt gen_tac >> Cases_on `ok (FQProperty n)` >> simp[] >> metis_tac[]
QED

Triviality fqs_agree:
  fqs_compatible p q ==>
  !x. fqs_gate p (FQProperty x) /\ fqs_gate q (FQProperty x) ==>
      fqev_fill F p x = fqev_fill F q x
Proof
  simp[fqs_compatible_def] >> strip_tac >> gen_tac >>
  first_x_assum (qspec_then `x` mp_tac) >>
  Cases_on `p x` >> Cases_on `q x` >> simp[fqs_gate_def,fqev_fill_def]
QED

Triviality fqs_pull_meet:
  !tree. fq_exec (fqs_gate (fqs_meet p q)) read (fqev_fill F (fqs_meet p q)) tree =
         fq_exec (fqs_gate (fqs_meet p q)) read (fqev_fill F p) tree
Proof
  irule fqs_cong >> gen_tac >> Cases_on `q x` >>
  simp[fqs_gate_def,fqs_meet_def,fqev_fill_def]
QED

Theorem fqs_partial_overlap:
  fqs_compatible p q /\ fqs_partial read p tree = (tp,FQValue a) /\
  fqs_partial read q tree = (tq,FQValue b) ==>
    tp = tq /\ a = b /\ fqs_partial read (fqs_meet p q) tree = (tp,FQValue a)
Proof
  simp[fqs_partial_def] >> strip_tac >> drule fqs_agree >>
  disch_then (mp_tac o MATCH_MP (Q.INST [`ra` |-> `read`,`rb` |-> `read`] fqs_overlap)) >>
  disch_then (qspecl_then [`tree`,`tp`,`tq`,`a`,`b`] mp_tac) >>
  simp[fqs_pull_meet,fqs_meet_gate]
QED

Definition fqs_single_def:
  fqs_single (i:num) (a:bool) x = if x = i then SOME a else NONE
End

Theorem fqs_single_compatible:
  fqs_compatible (fqs_single x a) (fqs_single y a)
Proof simp[fqs_compatible_def,fqs_single_def] >> rw[] >> gvs[]
QED

Theorem fqs_single_meet:
  x <> y ==> fqs_meet (fqs_single x a) (fqs_single y b) = K NONE
Proof strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `k` >> Cases_on `k = x` >>
  Cases_on `k = y` >> gvs[fqs_meet_def,fqs_single_def]
QED

Theorem fqs_no_absorb:
  MEM x xs /\ MEM y xs /\ x <> y ==>
    ~(?tree. !p. (?tr. fqs_partial read p tree = (tr,FQValue a)) <=>
                  fqev_decide a xs p = SOME a)
Proof
  strip_tac >> strip_tac >>
  `fqev_decide a xs (fqs_single x a) = SOME a /\
   fqev_decide a xs (fqs_single y a) = SOME a`
    by (simp[fqev_absorb,fqs_single_def] >> metis_tac[]) >>
  `?tx. fqs_partial read (fqs_single x a) tree = (tx,FQValue a)` by metis_tac[] >>
  `?ty. fqs_partial read (fqs_single y a) tree = (ty,FQValue a)` by metis_tac[] >>
  `fqs_partial read (fqs_meet (fqs_single x a) (fqs_single y a)) tree = (tx,FQValue a)`
    by metis_tac[fqs_partial_overlap,fqs_single_compatible] >>
  `fqev_decide a xs (K NONE) = SOME a` by metis_tac[fqs_single_meet] >>
  fs[fqev_absorb]
QED

Theorem fqs_two_members:
  ~(?tree. !p b. (?tr. fqs_partial read p tree = (tr,FQValue b)) <=>
                 fqev_decide a [1;2] p = SOME b)
Proof
  `MEM 1n [1;2] /\ MEM 2n [1;2] /\ 1n <> 2` by simp[] >>
  metis_tac[fqs_no_absorb]
QED

(* A second property address may answer “is this reading present here?”
   with an authorized Boolean at this cut. Only a positive reply allows
   the subsequent blocking value read. This is an additional interface. *)
Definition fqs_presence_def:
  fqs_presence present value ok prop p x <=>
    ok (FQProperty (present x)) /\ prop (present x) = IS_SOME (p x) /\
    !b. p x = SOME b ==> ok (FQProperty (value x)) /\ prop (value x) = b
End

Definition fqs_match_def:
  fqs_match present value x b yes no =
    FQTest (present x)
      (FQTest (value x) (if b then yes else no) (if b then no else yes)) no
End

Triviality fqs_push_result:
  SND (fq_push e t) = SND t
Proof Cases_on `t` >> simp[fq_push_def]
QED

Theorem fqs_match_reply:
  fqs_presence present value ok prop p x ==>
  SND (fq_exec ok read prop (fqs_match present value x b yes no)) =
  SND (fq_exec ok read prop (if p x = SOME b then yes else no))
Proof
  Cases_on `p x` >> Cases_on `b` >> simp[fqs_match_def,fqs_presence_def,fq_exec_def,LET_THM] >>
  rw[] >> gvs[fqs_push_result]
QED

Definition fqs_claim_def:
  fqs_claim a b present value [] = FQReturn (b <> a) /\
  fqs_claim a b present value (x::xs) =
    let tail = fqs_claim a b present value xs in
      if b = a then fqs_match present value x b (FQReturn T) tail
      else fqs_match present value x b tail (FQReturn F)
End

Theorem fqs_claim_run:
  !xs. EVERY (fqs_presence present value ok prop p) xs ==>
    SND (fq_exec ok read prop (fqs_claim a b present value xs)) =
    FQValue (fqev_decide a xs p = SOME b)
Proof
  Induct >> simp[fqs_claim_def,LET_THM,fq_exec_def] >- (Cases_on `a` >> simp[fqev_decide_def]) >>
  rpt strip_tac >> Cases_on `b = a`
  >- (pop_assum SUBST_ALL_TAC >>
      qpat_x_assum `fqs_presence _ _ _ _ _ _` (fn th => simp[MATCH_MP fqs_match_reply th,fqev_absorb]) >>
      Cases_on `p h = SOME a` >> fs[fq_exec_def,fqev_absorb] >> metis_tac[]) >>
  `b = ~a` by metis_tac[BOOL_CASES_AX] >> pop_assum SUBST_ALL_TAC >>
  qpat_x_assum `fqs_presence _ _ _ _ _ _` (fn th => simp[MATCH_MP fqs_match_reply th,fqev_neutral]) >>
  Cases_on `p h = SOME (~a)` >> fs[fq_exec_def,fqev_neutral] >> metis_tac[]
QED

(* Repeated occurrences of one key still need only one blocking query. *)
Triviality fqs_repeated:
  (!z. MEM z xs <=> z = x) ==> fqev_decide a xs p = p x
Proof
  strip_tac >>
  `!q. (EXISTS q xs <=> q x) /\ (EVERY q xs <=> q x)`
     by (simp[EVERY_MEM,EXISTS_MEM] >> metis_tac[]) >>
  Cases_on `p x` >> Cases_on `a` >> simp[fqev_decide_def] >> rw[] >> fs[]
QED

Triviality fqs_read_one:
  (?tr. fqs_partial read p (FQTest x (FQReturn T) (FQReturn F)) = (tr,FQValue b)) <=>
  p x = SOME b
Proof
  Cases_on `p x` >> simp[fqs_partial_def,fqs_gate_def,fqev_fill_def,fq_exec_def,LET_THM] >>
  Cases_on `x'` >> simp[fq_exec_def,LET_THM,fq_push_def] >> metis_tac[]
QED

Theorem fqs_serial_exact:
  (?tree. !p b. (?tr. fqs_partial read p tree = (tr,FQValue b)) <=>
                fqev_decide a xs p = SOME b) <=>
  !x y. MEM x xs /\ MEM y xs ==> x = y
Proof
  eq_tac >> strip_tac
  >- metis_tac[fqs_no_absorb] >>
  Cases_on `xs`
  >- (qexists_tac `FQReturn (~a)` >> simp[fqs_partial_def,fq_exec_def,fqev_decide_def] >> metis_tac[]) >>
  qexists_tac `FQTest h (FQReturn T) (FQReturn F)` >>
  `!z. MEM z (h::t) <=> z = h` by (fs[] >> metis_tac[]) >>
  simp[fqs_repeated,fqs_read_one] >> metis_tac[fqs_repeated]
QED

(* Even addresses carry authorized presence reports; an odd address carries
   a Boolean property only when its associated report says it is present. *)
Definition fqs_snapshot_gate_def:
  fqs_snapshot_gate p (FQRow s i) = F /\
  fqs_snapshot_gate (p:num -> bool option) (FQProperty k) =
    (EVEN k \/ IS_SOME (p (DIV2 (PRE k))))
End

Definition fqs_snapshot_bit_def:
  fqs_snapshot_bit (p:num -> bool option) k =
    if EVEN k then IS_SOME (p (DIV2 k)) else fqev_fill F p (DIV2 (PRE k))
End

Theorem fqs_snapshot_presence:
  fqs_presence (λx. 2*x) (λx. SUC (2*x)) (fqs_snapshot_gate p) (fqs_snapshot_bit p) p x
Proof
  Cases_on `p x` >>
  simp[fqs_presence_def,fqs_snapshot_gate_def,fqs_snapshot_bit_def,EVEN,EVEN_DOUBLE,fqev_fill_def]
QED

Theorem fqs_snapshot_run:
  SND (fq_exec (fqs_snapshot_gate p) read (fqs_snapshot_bit p)
               (fqs_claim a b (λx. 2*x) (λx. SUC (2*x)) xs)) =
    FQValue (fqev_decide a xs p = SOME b)
Proof irule fqs_claim_run >> simp[EVERY_MEM,fqs_snapshot_presence]
QED
