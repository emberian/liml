Theory fiberQuantifierPeekTrace
Ancestors fiberQuantifierPeek fiberQuantifierEvidence fiberQuantifierComposition
  fiberQuantifierSource fiberQuantifier scopedObservationMethods scopedOperationProgram
  environmentKnowledge derivedQueryQualification derivedQueryRanked alist numpair list option pair arithmetic combin

(* Splice each answered callee's primitive events, then the possibly
   unanswered frontier. The value part retains the encoded pair boundary. *)
Definition fqpt_expand_def:
  fqpt_expand r (t,u) =
    (FLAT (MAP (λ(key,w). FST (r key)) t) ++
      (case u of FQSAwait id A B i => FST (r (id,A,B,i)) | _ => []),
     fqp_publish u)
End

Theorem fqpt_expand_ask:
  fqpt_expand r (fqp_ask (SND o r) opid A B i k) =
  fqc_bind (r (opid,A,B,i))
    (λw. if so_value B w then fqpt_expand r (k w) else ([],NONE))
Proof
  Cases_on `r (opid,A,B,i)` >> Cases_on `r'` >>
  simp[fqp_ask_def,fqpt_expand_def,fqp_publish_def,fqc_bind_def,LET_THM,fqc_prefix_def] >>
  Cases_on `so_value B x` >> simp[fqpt_expand_def,fqp_publish_def,fqc_bind_def,LET_THM,fqc_prefix_def] >>
  Cases_on `k x` >> simp[fqpt_expand_def,LET_THM]
QED

Definition fqpt_route_def:
  fqpt_route A view reader peek self ok read p sub (id,dom,cod,arg) =
    if id = reader /\ dom = SONat /\ cod = SOPair SOBool A then
      fqc_gate ok [FQRow view arg] (fqc_row (read view arg))
    else if id = peek /\ dom = A /\ cod = fqp_status then
      fqc_gate ok [FQProperty arg] (fqp_encode (p arg))
    else if id = self /\ dom = SONat /\ cod = fqp_status then sub arg
    else ([],NONE)
End

Definition fqpt_stage_def:
  fqpt_stage A a view reader peek self ok read p 0 i = ([],NONE) /\
  fqpt_stage A a view reader peek self ok read p (SUC n) i =
    let r = fqpt_route A view reader peek self ok read p
          (fqpt_stage A a view reader peek self ok read p n)
    in fqpt_expand r (fqs_machine (SUC (SUC (SUC 0))) (SND o r)
         (so_run_with so_terms [i] [] [] (fqp_source A a reader peek self)))
End

Definition fqpt_scans_def:
  fqpt_scans a p view i [] = [FQRow view i] /\
  fqpt_scans a p view i (x::xs) =
    FQRow view i :: FQProperty x ::
      (if p x = SOME a then [] else fqpt_scans a p view (SUC i) xs)
End

Triviality fqpt_typed[simp]:
  so_value fqp_status (fqp_encode b)
Proof Cases_on `b` >> simp[fqp_status_def,fqp_encode_def,fqs_word_def,so_value_def] >>
  rw[] >> simp[]
QED

Triviality fqpt_zero[simp]:
  !A. so_value A 0
Proof Induct >> simp[so_value_def]
QED

Triviality fqpt_result:
  so_value fqp_status w ==> fqpt_expand r (fqp_result w) = ([],SOME w)
Proof simp[fqp_result_def,fqpt_expand_def,fqp_publish_def]
QED

Triviality fqpt_hit:
  fqp_hit a (fqp_encode result) <=> result = SOME a
Proof Cases_on `result` >> Cases_on `a` >> simp[fqp_hit_def,fqp_encode_def,fqs_word_def] >>
  Cases_on `x` >> simp[]
QED

Triviality fqpt_merge:
  result <> SOME a ==>
  fqp_merge a (fqp_encode result) (fqp_encode tail) =
  fqp_encode (fqev_join a result tail)
Proof
  Cases_on `result` >> Cases_on `tail` >> Cases_on `a` >>
  simp[fqp_merge_def,fqpt_hit,fqp_encode_def,fqs_word_def,fqev_join_def] >>
  rw[] >> gvs[fqp_encode_def,fqs_word_def]
QED

Triviality fqpt_delay_cat:
  !es. fqc_delay ok es (fqc_delay ok fs z) = fqc_delay ok (es ++ fs) z
Proof Induct >> simp[fqc_delay_def]
QED

Triviality fqpt_sing:
  fqev_decide a [x] p = p x
Proof Cases_on `p x` >> Cases_on `a` >> simp[fqev_decide_def] >> rw[] >> gvs[]
QED

Triviality fqpt_cons:
  fqev_decide a (x::xs) p = fqev_join a (p x) (fqev_decide a xs p)
Proof
  `x::xs = [x] ++ xs` by simp[] >>
  metis_tac[fqev_append,fqpt_sing]
QED

Triviality fqpt_gate_cons:
  fqc_gate ok (e::es) w = fqc_delay ok [e] (fqc_gate ok es w)
Proof simp[fqc_gate_def,fqpt_delay_cat]
QED
Triviality fqpt_gate_nil[simp]:
  fqc_gate ok [] w = ([],SOME w)
Proof simp[fqc_gate_def,fqc_delay_def]
QED
Triviality fqpt_absorb_join:
  fqev_join a (SOME a) r = SOME a
Proof simp[fqev_join_def]
QED
Triviality fqpt_merge_typed:
  so_value fqp_status (fqp_merge a (fqp_encode b) (fqp_encode c))
Proof rw[fqp_merge_def] >> simp[]
QED

(* Runs recursively resolved from the actual lexical source. Rows may
   repeat and only the prefix through the first observed absorber is read.
   With no absorber the final request for the sentinel is obligatory. *)
Theorem fqpt_run:
  ALL_DISTINCT [reader;peek;self] ==>
  !xs i n. EVERY (so_value A) xs /\ fq_rows read view i xs /\ LENGTH xs < n ==>
  fqpt_stage A a view reader peek self ok read p n i =
    fqc_gate ok (fqpt_scans a p view i xs) (fqp_encode (fqev_decide a xs p))
Proof
  strip_tac >> Induct >> gen_tac >> Cases_on `n` >> simp[] >> rpt strip_tac
  >- (`read view i = NONE` by
        (fs[fq_rows_def] >> first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
      simp[fqpt_stage_def,fqp_source_run,fqp_dialog_def,fqpt_expand_ask,LET_THM,
           fqpt_route_def,fqc_gate_bind,fqc_row_def,so_value_def,fqpt_result,
           fqpt_scans_def,fqev_decide_def] >> simp[fqpt_gate_cons]) >>
  `read view i = SOME h /\ fq_rows read view (SUC i) xs` by
    (fs[fq_rows_def] >> conj_tac
     >- (qpat_x_assum `!j. read _ _ = _` (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
     gen_tac >> qpat_x_assum `!j. read _ _ = _` (qspec_then `SUC j` mp_tac) >>
     simp[oEL_def,ADD_CLAUSES]) >>
  rename1 `fqpt_stage _ _ _ _ _ _ _ _ _ (SUC fuel) _ = _` >>
  `fqpt_stage A a view reader peek self ok read p fuel (SUC i) =
   fqc_gate ok (fqpt_scans a p view (SUC i) xs) (fqp_encode (fqev_decide a xs p))`
    by (first_x_assum irule >> fs[]) >>
  fs[] >> Cases_on `p h = SOME a` >>
  simp[fqpt_stage_def,fqp_source_run,fqp_dialog_def,fqpt_expand_ask,LET_THM,
       fqpt_route_def,fqc_gate_bind,fqc_row_def,so_value_def,fqpt_result,
       fqpt_scans_def,fqpt_cons,fqpt_absorb_join,
       fqpt_hit,GSYM ADD1,fqpt_merge,fqpt_merge_typed] >>
  simp[fqc_gate_def,fqpt_delay_cat]
QED

Triviality fqpt_shadow:
  SND (fqpt_expand r z) = fqp_publish (SND z)
Proof Cases_on `z` >> simp[fqpt_expand_def]
QED

Triviality fqpt_agrees:
  (!i. db (reader,SONat,SOPair SOBool A,i) = env (reader,SONat,SOPair SOBool A,i)) /\
  (!k. db (peek,A,fqp_status,k) = env (peek,A,fqp_status,k)) /\
  (!i. db (self,SONat,fqp_status,i) = env (self,SONat,fqp_status,i)) ==>
  fqp_dialog A a db reader peek self i = fqp_dialog A a env reader peek self i
Proof strip_tac >> simp[fqp_dialog_def,fqp_ask_def,LET_THM]
QED

Definition fqpt_environment_def:
  fqpt_environment A a v reader peek self prim facts methods ok read p <=>
    ALL_DISTINCT [reader;peek;self] /\ prim reader /\ prim peek /\ ~prim self /\
    methods self = fqp_source A a reader peek self /\
    (!i. facts (reader,SONat,SOPair SOBool A,i) =
         SND (fqc_gate ok [FQRow v i] (fqc_row (read v i)))) /\
    (!x. facts (peek,A,fqp_status,x) =
         SND (fqc_gate ok [FQProperty x] (fqp_encode (p x))))
End

Triviality fqpt_panel_step:
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit (SUC n) d) d key =
  dqq_worker so_terms prim methods dqq_admit (dqq_budget methods) d
    (dqr_cut facts (dqq_panels so_terms prim facts methods dqq_admit n (SUC d))) key
Proof simp[dqq_panels_def,dqr_lookup_def,LET_THM,ALOOKUP_def]
QED

Theorem fqpt_panels:
  fqpt_environment A a view reader peek self prim facts methods ok read p ==>
  !n d i. dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit n d) d
                   (self,SONat,fqp_status,i) =
          SND (fqpt_stage A a view reader peek self ok read p n i)
Proof
  strip_tac >> Induct
  >- simp[dqq_panels_def,dqr_lookup_def,ALOOKUP_def,fqpt_stage_def] >>
  rpt gen_tac >>
  fs[fqpt_environment_def] >>
  qpat_assum `methods self = _` (fn src => simp[fqpt_panel_step,MATCH_MP fqp_worker src,fqpt_stage_def,fqpt_shadow,LET_THM,fqp_source_run]) >>
  AP_TERM_TAC >> AP_TERM_TAC >> irule fqpt_agrees >>
  simp[dqr_import_def,dqr_cut_def,fqpt_route_def]
QED

Triviality fqpt_gate_word:
  !es. SND (fqc_gate ok es w) = if EVERY ok es then SOME w else NONE
Proof Induct >> simp[fqpt_gate_cons,fqc_delay_def,fqc_prefix_def] >>
  gen_tac >> Cases_on `ok h` >> simp[]
QED

Theorem fqpt_network:
  fqpt_environment A a view reader peek self prim facts methods ok read p /\
  EVERY (so_value A) xs /\ fq_rows read view i xs /\ LENGTH xs < n ==>
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit n d) d
             (self,SONat,fqp_status,i) =
  if EVERY ok (fqpt_scans a p view i xs) then SOME (fqp_encode (fqev_decide a xs p))
  else NONE
Proof
  strip_tac >>
  `ALL_DISTINCT [reader;peek;self]` by metis_tac[fqpt_environment_def] >>
  drule fqpt_panels >> disch_then (qspecl_then [`n`,`d`,`i`] SUBST1_TAC) >>
  qpat_assum `ALL_DISTINCT _` (fn th => mp_tac (Q.SPECL [`xs`,`i`,`n`] (MATCH_MP fqpt_run th))) >> impl_tac >- simp[] >> disch_then SUBST1_TAC >> simp[fqpt_gate_word]
QED

Triviality fqpt_gate_wait:
  !paid. EVERY ok paid /\ ~ok e ==>
    fqc_gate ok (paid ++ e::later) w = (paid ++ [e],NONE)
Proof Induct >> simp[fqpt_gate_cons,fqc_delay_def,fqc_prefix_def]
QED

Theorem fqpt_first_withheld:
  ALL_DISTINCT [reader;peek;self] /\ EVERY (so_value A) xs /\
  fq_rows read view i xs /\ LENGTH xs < n /\
  fqpt_scans a p view i xs = paid ++ e::later /\ EVERY ok paid /\ ~ok e ==>
  fqpt_stage A a view reader peek self ok read p n i = (paid ++ [e],NONE)
Proof strip_tac >> qpat_assum `ALL_DISTINCT _` (fn th => mp_tac (Q.SPECL [`xs`,`i`,`n`] (MATCH_MP fqpt_run th))) >> impl_tac >- simp[] >> disch_then SUBST1_TAC >> simp[fqpt_gate_wait]
QED

(* A validated immutable table supplies each visited peek's partial Boolean
   and its cut-relative origin, including the insertion position of a gap. *)
Theorem fqpt_rooted:
  tables root = SOME (tableid,rows) /\ ek_good A (ek_cells method rows) /\
  EVERY (so_value A) xs /\ fq_rows read view i xs /\ LENGTH xs < n /\
  ALL_DISTINCT [reader;peek;self] ==>
  let p = ek_find (ek_cells method rows) in
    (fqpt_stage A a view reader peek self ok read p n i =
       fqc_gate ok (fqpt_scans a p view i xs) (fqp_encode (fqev_decide a xs p))) /\
    (!x. MEM x xs ==> ek_run A tyid world tables (SOME (root,method)) x =
       EKAnswer (p x) (ek_origin world root method tyid tableid x
                       (ek_rank x (ek_cells method rows)) (p x)))
Proof
  strip_tac >> PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >> conj_tac
  >- (qpat_assum `ALL_DISTINCT _` (fn th => irule (Q.SPECL [`xs`,`i`,`n`] (MATCH_MP fqpt_run th))) >> simp[]) >>
  fs[EVERY_MEM,ek_run_def,LET_THM]
QED

Definition fqpt_rank_def:
  fqpt_rank a p [] = 1n /\
  fqpt_rank a p (x::xs) = if p x = SOME a then 1 else SUC (fqpt_rank a p xs)
End

Triviality fqpt_rank_nz[simp]:
  fqpt_rank a p xs <> 0
Proof Cases_on `xs` >> rw[fqpt_rank_def]
QED

val source_three = SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `0`] fqp_source_run);

(* Even fully authorized primitives cannot produce a reply after a recursive
   import runs off the panel. A decisive occurrence uses exactly its own
   row's rank, while a suffix with no absorber also needs the closing row. *)
Theorem fqpt_rank_word:
  ALL_DISTINCT [reader;peek;self] ==>
  !xs i n. EVERY (so_value A) xs /\ fq_rows read view i xs ==>
  SND (fqpt_stage A a view reader peek self ok read p n i) =
  if fqpt_rank a p xs <= n /\ EVERY ok (fqpt_scans a p view i xs)
  then SOME (fqp_encode (fqev_decide a xs p)) else NONE
Proof
  strip_tac >> Induct >> gen_tac >> Cases_on `n` >>
  simp[fqpt_stage_def] >> rpt strip_tac
  >- (`read view i = NONE` by
      (fs[fq_rows_def] >> first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
      Cases_on `ok (FQRow view i)` >>
      simp[fqpt_rank_def,fqpt_scans_def,fqpt_shadow,LET_THM,source_three,
        fqp_dialog_def,fqp_ask_def,fqpt_route_def,fqpt_gate_word,fqc_row_def,
        fqp_result_def,fqp_publish_def,so_value_def,fqev_decide_def]) >>
  `read view i = SOME h /\ fq_rows read view (SUC i) xs` by
    (fs[fq_rows_def] >> conj_tac
     >- (qpat_x_assum `!j. read _ _ = _` (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
     gen_tac >> qpat_x_assum `!j. read _ _ = _` (qspec_then `SUC j` mp_tac) >>
     simp[oEL_def,ADD_CLAUSES]) >>
  qpat_x_assum `!i n. _` (qspecl_then [`SUC i`,`n'`] mp_tac) >>
  impl_tac >- fs[] >> strip_tac >> fs[] >>
  Cases_on `ok (FQRow view i)` >> Cases_on `ok (FQProperty h)` >>
  Cases_on `p h = SOME a` >>
  Cases_on `fqpt_rank a p xs <= n' /\ EVERY ok (fqpt_scans a p view (SUC i) xs)` >>
  simp[fqpt_rank_def,fqpt_scans_def,fqpt_cons,fqpt_shadow,LET_THM,source_three,
    fqp_dialog_def,fqp_ask_def,fqpt_route_def,fqpt_gate_word,fqc_row_def,GSYM ADD1,
    fqp_result_def,fqp_publish_def,so_value_def,fqpt_hit,fqpt_merge,fqpt_absorb_join,
    fqpt_merge_typed] >>
  metis_tac[]
QED

Theorem fqpt_network_rank:
  fqpt_environment A a view reader peek self prim facts methods ok read p /\
  EVERY (so_value A) xs /\ fq_rows read view i xs ==>
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit n d) d
             (self,SONat,fqp_status,i) =
  if fqpt_rank a p xs <= n /\ EVERY ok (fqpt_scans a p view i xs)
  then SOME (fqp_encode (fqev_decide a xs p)) else NONE
Proof
  strip_tac >>
  `ALL_DISTINCT [reader;peek;self]` by metis_tac[fqpt_environment_def] >>
  drule fqpt_panels >> disch_then (qspecl_then [`n`,`d`,`i`] SUBST1_TAC) >>
  qpat_assum `ALL_DISTINCT _` (fn th => irule (Q.SPECL [`xs`,`i`,`n`] (MATCH_MP fqpt_rank_word th))) >>
  simp[]
QED

Triviality fqpt_encode_inj[simp]:
  !u v. fqp_encode u = fqp_encode v <=> u = v
Proof Cases >> Cases >> simp[fqp_encode_def,fqs_word_def] >> rw[] >> gvs[]
QED

Theorem fqpt_network_forced:
  fqpt_environment A a view reader peek self prim facts methods ok read p /\
  EVERY (so_value A) xs /\ fq_rows read view i xs ==>
  (dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit n d) d
              (self,SONat,fqp_status,i) = SOME (fqp_encode (SOME b)) <=>
   fqpt_rank a p xs <= n /\ EVERY ok (fqpt_scans a p view i xs) /\
   !v. fqev_extends p v ==> fqev_eval a xs v = b)
Proof
  strip_tac >> drule_all fqpt_network_rank >>
  disch_then (qspecl_then [`n`,`d`] SUBST1_TAC) >>
  rw[] >> gvs[fqev_exact,CONJ_ASSOC]
QED
