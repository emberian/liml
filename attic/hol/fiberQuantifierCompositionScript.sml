Theory fiberQuantifierComposition
Ancestors
  fiberQuantifierSource fiberQuantifier scopedOperationProgram scopedObservationMethods
  derivedQueryQualification derivedQueryRanked alist
  numpair list option pair arithmetic combin pred_set

Datatype: fqc_method = FQCRoot | FQCLoop som_selector
End
Datatype: fqc_import = FQCReader som_selector | FQCProperty | FQCInvoke fqc_method
End

(* Stop at an unresolved callee with the primitive trace it accumulated.
   A recursive alias itself contributes no primitive event. *)
Definition fqc_prefix_def:
  fqc_prefix es z = (es ++ FST z,SND z)
End
Triviality fqc_nil[simp]: fqc_prefix [] z = z
Proof Cases_on `z` >> simp[fqc_prefix_def]
QED
Definition fqc_bind_def:
  fqc_bind (xs,NONE) k = (xs,NONE) /\
  fqc_bind (xs,SOME w) k = fqc_prefix xs (k w)
End
Triviality fqc_bind_prefix:
  fqc_bind (fqc_prefix es z) k = fqc_prefix es (fqc_bind z k)
Proof Cases_on `z` >> Cases_on `r` >> simp[fqc_bind_def,fqc_prefix_def]
QED
Definition fqc_delay_def:
  fqc_delay ok [] z = z /\
  fqc_delay ok (e::es) z =
    if ok e then fqc_prefix [e] (fqc_delay ok es z) else ([e],NONE)
End
Definition fqc_gate_def:
  fqc_gate ok es w = fqc_delay ok es ([],SOME w)
End
Triviality fqc_bind_delay:
  !xs. fqc_bind (fqc_delay ok xs z) k = fqc_delay ok xs (fqc_bind z k)
Proof Induct >> simp[fqc_delay_def] >> gen_tac >> IF_CASES_TAC >>
  simp[fqc_bind_prefix,fqc_bind_def]
QED
Triviality fqc_delay_append:
  !xs. fqc_delay ok xs (fqc_delay ok ys z) = fqc_delay ok (xs ++ ys) z
Proof Induct >> simp[fqc_delay_def]
QED
Theorem fqc_gate_bind:
  fqc_bind (fqc_gate ok xs w) k = fqc_delay ok xs (k w)
Proof simp[fqc_gate_def,fqc_bind_delay,fqc_bind_def]
QED

Definition fqc_expand_def:
  fqc_expand resolve (t,u) =
    (FLAT (MAP (λ(key,w). FST (resolve key)) t) ++
      (case u of FQSAwait alias A B i => FST (resolve (alias,A,B,i)) | _ => []),
     fqs_publish u)
End

Theorem fqc_expand_ask:
  fqc_expand r (fqs_ask (SND o r) alias B i k) =
  fqc_bind (r (alias,SONat,B,i))
    (λw. if so_value B w then fqc_expand r (k w) else ([],NONE))
Proof
  Cases_on `r (alias,SONat,B,i)` >> Cases_on `r'` >>
  simp[fqs_ask_def,fqc_expand_def,fqs_publish_def,fqc_bind_def,LET_THM,fqc_prefix_def] >>
  Cases_on `so_value B x` >> simp[fqc_bind_def,fqc_expand_def,fqs_publish_def,fqc_prefix_def] >>
  Cases_on `k x` >> simp[fqc_expand_def,LET_THM]
QED

Definition fqc_source_def:
  fqc_source slot neutral FQCRoot =
    fqs_public neutral (slot (FQCInvoke (FQCLoop SomBefore)))
      (slot (FQCInvoke (FQCLoop SomAfter))) (slot (FQCInvoke (FQCLoop SomAdded)))
      (slot (FQCReader SomLost)) /\
  fqc_source slot neutral (FQCLoop v) =
    fqs_walker neutral (slot (FQCReader v)) (slot FQCProperty) (slot (FQCInvoke (FQCLoop v)))
End
Definition fqc_row_def:
  fqc_row NONE = npair 0 0 /\ fqc_row (SOME x) = npair 1 x
End

(* Slot assignment and lexical routing are explicit. The definitions work
   with any admitted naming scheme satisfying decode (slot k) = SOME k. *)
Definition fqc_route_def:
  fqc_route decode ok read prop sub (alias,A,B,i) =
    if A <> SONat then ([],NONE)
    else case decode alias of
        SOME (FQCReader v) => if B = SOPair SOBool SONat then
          fqc_gate ok [FQRow v i] (fqc_row (read v i)) else ([],NONE)
      | SOME FQCProperty => if B = SOBool then
          fqc_gate ok [FQProperty i] (fqs_word (prop i)) else ([],NONE)
      | SOME (FQCInvoke m) => if B = SOBool then sub m i else ([],NONE)
      | NONE => ([],NONE)
End
Definition fqc_stage_def:
  fqc_stage slot decode neutral ok read prop 0 m i = ([],NONE) /\
  fqc_stage slot decode neutral ok read prop (SUC n) m i =
    let resolve = fqc_route decode ok read prop (fqc_stage slot decode neutral ok read prop n)
    in fqc_expand resolve (fqs_machine (SUC (SUC (SUC 0))) (SND o resolve)
        (so_run_with so_terms [i] [] [] (fqc_source slot neutral m)))
End

Triviality fqc_value:
  fqc_expand r (fqs_result (fqs_word b)) = ([],SOME (fqs_word b))
Proof Cases_on `b` >> simp[fqs_result_def,fqs_word_def,fqc_expand_def,fqs_publish_def,fqc_prefix_def]
QED

Triviality fqc_expand_typed:
  SND (fqc_expand r z) = SOME w ==> w <= 1
Proof Cases_on `z` >> rename1 `(xs,u)` >> Cases_on `u` >>
  simp[fqc_expand_def,fqs_publish_def] >> rw[] >> gvs[]
QED
Triviality fqc_stage_typed:
  SND (fqc_stage slot decode neutral ok read prop n m i) = SOME w ==> w <= 1
Proof Cases_on `n` >> simp[fqc_stage_def,LET_THM] >> metis_tac[fqc_expand_typed]
QED

Triviality fqc_pass:
  fqc_bind (fqc_stage slot decode neutral ok read prop n m i)
    (λw. if w <= 1 then ([],SOME w) else ([],NONE)) =
  fqc_stage slot decode neutral ok read prop n m i
Proof
  Cases_on `fqc_stage slot decode neutral ok read prop n m i` >>
  Cases_on `r` >> gvs[fqc_bind_def] >>
  `x <= 1` by metis_tac[fqc_stage_typed,pairTheory.SND] >> simp[fqc_prefix_def]
QED
Theorem fqc_walker_three = SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `0`] fqs_walker_source)
Theorem fqc_public_three = SIMP_RULE (srw_ss()) [] (Q.INST [`k` |-> `0`] fqs_public_source)

Triviality fqc_loop_step:
  (!k. decode (slot k) = SOME k) ==>
  fqc_stage slot decode neutral ok read prop (SUC n) (FQCLoop v) i =
  fqc_delay ok [FQRow v i]
    (case read v i of NONE => ([],SOME (fqs_word neutral))
     | SOME x => fqc_delay ok [FQProperty x]
        (if prop x = neutral then fqc_stage slot decode neutral ok read prop n (FQCLoop v) (SUC i)
         else ([],SOME (fqs_word (~neutral)))))
Proof
  strip_tac >> Cases_on `read v i` >> Cases_on `neutral` >>
  simp[fqc_stage_def,fqc_source_def,fqc_walker_three,fqs_walk_dialog_def,
       fqc_expand_ask,fqc_route_def,fqc_gate_bind,fqc_row_def,so_value_def,
       fqc_value,fqs_word_def,LET_THM] >>
  Cases_on `prop x` >>
  simp[fqc_expand_ask,fqc_route_def,fqc_gate_bind,fqs_word_def,so_value_def,
       fqs_result_def,fqc_expand_def,fqs_publish_def] >>
  simp[GSYM ADD1,fqc_pass]
QED

Triviality fqc_rows0:
  fq_rows read view i [] ==> read view i = NONE
Proof simp[fq_rows_def] >> strip_tac >> pop_assum (qspec_then `0` mp_tac) >> simp[oEL_def]
QED
Triviality fqc_rows1:
  fq_rows read view i (x::xs) ==>
  read view i = SOME x /\ fq_rows read view (SUC i) xs
Proof
  rw[fq_rows_def] >- (first_x_assum (qspec_then `0` mp_tac) >> simp[oEL_def]) >>
  first_x_assum (qspec_then `SUC j` mp_tac) >> simp[oEL_def,ADD_CLAUSES]
QED
Triviality fqc_gate_cons:
  fqc_gate ok (e::es) w = fqc_delay ok [e] (fqc_gate ok es w)
Proof simp[fqc_gate_def,fqc_delay_append]
QED
Triviality fqc_gate_nil[simp]:
  fqc_gate ok [] w = ([],SOME w)
Proof simp[fqc_gate_def,fqc_delay_def]
QED

(* A resident has one rank for each visited element plus the sentinel.
   Earlier short circuits may finish at a smaller rank. *)
Theorem fqc_loop:
  (!k. decode (slot k) = SOME k) ==>
  !xs i n. fq_rows read v i xs /\ LENGTH xs < n ==>
  fqc_stage slot decode (~a) ok read prop n (FQCLoop v) i =
  fqc_gate ok (fq_scans a prop v i xs) (fqs_word (fq_value a prop xs))
Proof
  strip_tac >> Induct >> gen_tac >> Cases_on `n` >> simp[] >>
  rpt strip_tac
  >- (drule fqc_rows0 >> strip_tac >>
      simp[fqc_loop_step,fq_scans_def,fq_value_def,fq_hits_def,fqc_gate_cons]) >>
  drule fqc_rows1 >> strip_tac >>
  Cases_on `prop h = a` >>
  simp[fqc_loop_step,fq_scans_def,fq_value_def,fq_hits_def,fqc_gate_cons] >>
  metis_tac[fq_value_def]
QED

Triviality fqc_bind_cong:
  (!w. SND z = SOME w ==> k w = h w) ==>
  fqc_bind z k = fqc_bind z h
Proof Cases_on `z` >> Cases_on `r` >> simp[fqc_bind_def]
QED

Triviality fqc_root_step:
  (!k. decode (slot k) = SOME k) ==>
  fqc_stage slot decode neutral ok read prop (SUC n) FQCRoot ignored =
  fqc_bind (fqc_stage slot decode neutral ok read prop n (FQCLoop SomBefore) 0)
    (λw. if w = fqs_word neutral then
           fqc_stage slot decode neutral ok read prop n (FQCLoop SomAdded) 0
         else fqc_delay ok [FQRow SomLost 0]
           (if read SomLost 0 = NONE then ([],SOME (fqs_word (~neutral)))
            else fqc_stage slot decode neutral ok read prop n (FQCLoop SomAfter) 0))
Proof
  strip_tac >>
  simp[fqc_stage_def,fqc_source_def,fqc_public_three,fqs_port_dialog_def,
       fqc_expand_ask,fqc_route_def,LET_THM] >>
  irule fqc_bind_cong >> gen_tac >> strip_tac >>
  `w <= 1` by metis_tac[fqc_stage_typed] >>
  Cases_on `w = fqs_word neutral` >> Cases_on `read SomLost 0` >>
  simp[fqc_expand_ask,fqc_route_def,fqc_gate_bind,so_value_def,fqc_row_def,
       fqs_result_def,fqc_expand_def,fqs_publish_def,fqc_pass] >>
  Cases_on `neutral` >> simp[fqs_word_def]
QED

Triviality fqc_mounted_result:
  fq_mount read old new added lost ==>
  (if fq_hits a prop old then
     (if lost = [] then a else fq_value a prop new)
   else fq_value a prop added) = fq_value a prop new
Proof
  simp[fq_mount_def,fq_hits_def,fq_value_def,EXISTS_MEM] >> rpt strip_tac >>
  Cases_on `?x. prop x = a /\ MEM x old` >> simp[] >>
  Cases_on `lost = []` >> fs[pred_setTheory.EXTENSION] >> metis_tac[MEMBER_NOT_EMPTY]
QED

(* Each child activation takes its own rank. The three scans run as siblings
   of the entry, so their lengths need not be added. An unpaid primitive is
   included in the returned trace, even when it lives in a deeply nested tail. *)
Theorem fqc_cascade:
  (!k. decode (slot k) = SOME k) /\ fq_mount read old new added lost /\
  LENGTH old < n /\ LENGTH new < n /\ LENGTH added < n ==>
  fqc_stage slot decode (~a) ok read prop (SUC n) FQCRoot ignored =
  fqc_gate ok (fq_demands a prop old new added lost) (fqs_word (fq_value a prop new))
Proof
  strip_tac >>
  `read SomLost 0 = oEL 0 lost` by fs[fq_mount_def,fq_rows_def] >>
  drule fqc_mounted_result >> disch_then (qspecl_then [`prop`,`a`] assume_tac) >> fs[fq_mount_def] >>
  `!side xs. fq_rows read side 0 xs /\ LENGTH xs < n ==>
    fqc_stage slot decode (~a) ok read prop n (FQCLoop side) 0 =
    fqc_gate ok (fq_scans a prop side 0 xs) (fqs_word (fq_value a prop xs))`
    by metis_tac[fqc_loop] >>
  `fqc_stage slot decode (~a) ok read prop n (FQCLoop SomBefore) 0 =
   fqc_gate ok (fq_scans a prop SomBefore 0 old) (fqs_word (fq_value a prop old))` by metis_tac[] >>
  `fqc_stage slot decode (~a) ok read prop n (FQCLoop SomAfter) 0 =
   fqc_gate ok (fq_scans a prop SomAfter 0 new) (fqs_word (fq_value a prop new))` by metis_tac[] >>
  `fqc_stage slot decode (~a) ok read prop n (FQCLoop SomAdded) 0 =
   fqc_gate ok (fq_scans a prop SomAdded 0 added) (fqs_word (fq_value a prop added))` by metis_tac[] >>
  simp[fqc_root_step,fqc_gate_bind,fq_demands_def] >>
  `(fqs_word (fq_value a prop old) = fqs_word (~a)) <=> ~fq_hits a prop old`
    by (Cases_on `a` >> simp[fq_value_def,fqs_word_def] >> rw[]) >>
  Cases_on `fq_hits a prop old` >> Cases_on `lost` >>
  gvs[fqc_gate_def,fqc_delay_append,oEL_def,fq_value_def] >>
  simp[fqc_delay_def,fqc_prefix_def] >>
  Cases_on `fq_hits a prop new` >> Cases_on `fq_hits a prop added` >> Cases_on `a` >> gvs[]
QED

Definition fqc_answer_def:
  fqc_answer (FQValue b) = SOME (fqs_word b) /\
  fqc_answer (FQPark e) = NONE /\ fqc_answer (FQMismatch e) = NONE
End
Triviality fqc_limit:
  !es. fqc_gate ok es (fqs_word b) =
    let (t,u) = fq_limit ok es (FQValue b) in (t,fqc_answer u)
Proof
  Induct >> simp[fqc_gate_def,fqc_delay_def,fq_limit_def,fqc_answer_def] >>
  gen_tac >> IF_CASES_TAC >> simp[fqc_answer_def] >>
  Cases_on `fq_limit ok es (FQValue b)` >> gvs[fqc_gate_def,fqc_prefix_def,fq_push_def]
QED

Theorem fqc_source_composition:
  (!k. decode (slot k) = SOME k) /\ fq_mount read old new added lost /\
  LENGTH old < n /\ LENGTH new < n /\ LENGTH added < n ==>
  fqc_stage slot decode (~a) ok read prop (SUC n) FQCRoot ignored =
  let (trace,out) = fq_exec ok read prop (fq_port a old new added lost)
  in (trace,fqc_answer out)
Proof strip_tac >> drule_all fqc_cascade >> simp[fq_port_partial,fqc_limit]
QED

(* The exported family contains precisely three walkers. Requiring agreement
   only on admitted imports leaves unrelated names and signatures unrestricted. *)
Definition fqc_walker_view_def:
  fqc_walker_view v <=> v = SomBefore \/ v = SomAfter \/ v = SomAdded
End
Definition fqc_admitted_def:
  fqc_admitted FQCRoot = T /\ fqc_admitted (FQCLoop v) = fqc_walker_view v
End
Definition fqc_agrees_def:
  fqc_agrees slot db env <=>
    (!v i. fqc_walker_view v \/ v = SomLost ==>
      db (slot (FQCReader v),SONat,SOPair SOBool SONat,i) =
      env (slot (FQCReader v),SONat,SOPair SOBool SONat,i)) /\
    (!i. db (slot FQCProperty,SONat,SOBool,i) = env (slot FQCProperty,SONat,SOBool,i)) /\
    !m i. fqc_admitted m ==>
      db (slot (FQCInvoke m),SONat,SOBool,i) = env (slot (FQCInvoke m),SONat,SOBool,i)
End

Triviality fqc_walker_cong:
  fqc_walker_view v /\ fqc_agrees slot db env ==>
  fqs_walk_dialog db b (slot (FQCReader v)) (slot FQCProperty) (slot (FQCInvoke (FQCLoop v))) i =
  fqs_walk_dialog env b (slot (FQCReader v)) (slot FQCProperty) (slot (FQCInvoke (FQCLoop v))) i
Proof
  strip_tac >>
  `!i. db (slot (FQCReader v),SONat,SOPair SOBool SONat,i) =
    env (slot (FQCReader v),SONat,SOPair SOBool SONat,i)` by metis_tac[fqc_agrees_def] >>
  `!i. db (slot (FQCInvoke (FQCLoop v)),SONat,SOBool,i) =
    env (slot (FQCInvoke (FQCLoop v)),SONat,SOBool,i)` by metis_tac[fqc_agrees_def,fqc_admitted_def] >>
  fs[fqc_agrees_def] >> simp[fqs_walk_dialog_def,fqs_ask_def,LET_THM]
QED
Triviality fqc_root_cong:
  fqc_agrees slot db env ==>
  fqs_port_dialog db b (slot (FQCInvoke (FQCLoop SomBefore))) (slot (FQCInvoke (FQCLoop SomAfter)))
    (slot (FQCInvoke (FQCLoop SomAdded))) (slot (FQCReader SomLost)) =
  fqs_port_dialog env b (slot (FQCInvoke (FQCLoop SomBefore))) (slot (FQCInvoke (FQCLoop SomAfter)))
    (slot (FQCInvoke (FQCLoop SomAdded))) (slot (FQCReader SomLost))
Proof
  strip_tac >>
  `!v i. fqc_walker_view v ==> db (slot (FQCInvoke (FQCLoop v)),SONat,SOBool,i) =
    env (slot (FQCInvoke (FQCLoop v)),SONat,SOBool,i)` by metis_tac[fqc_agrees_def,fqc_admitted_def] >>
  fs[fqc_agrees_def] >> simp[fqs_port_dialog_def,fqs_ask_def,LET_THM,fqc_walker_view_def]
QED
Triviality fqc_shadow:
  SND (fqc_expand r z) = fqs_publish (SND z)
Proof Cases_on `z` >> simp[fqc_expand_def]
QED

Theorem fqc_worker_erases:
  fqc_admitted m /\ methods (slot (FQCInvoke m)) = fqc_source slot neutral m /\
  fqc_agrees slot (physical o dqr_import (primitives o FST) distance)
    (SND o fqc_route decode ok read prop (fqc_stage slot decode neutral ok read prop n)) ==>
  dqq_worker so_terms primitives methods dqq_admit (dqq_budget methods) distance physical
    (slot (FQCInvoke m),SONat,SOBool,i) =
  SND (fqc_stage slot decode neutral ok read prop (SUC n) m i)
Proof
  Cases_on `m` >> simp[fqc_source_def,fqc_admitted_def] >> strip_tac >>
  imp_res_tac fqs_public_worker >> imp_res_tac fqs_walker_worker >>
  simp[fqc_stage_def,fqc_shadow,fqc_source_def,
       fqc_walker_three,fqc_public_three,LET_THM] >>
  AP_TERM_TAC >> AP_TERM_TAC >> metis_tac[fqc_root_cong,fqc_walker_cong]
QED

(* A source environment fixes the four imported readers, one property, and
   the four resident declarations. All other database keys remain arbitrary. *)
Definition fqc_environment_def:
  fqc_environment slot decode prim methods facts neutral ok read prop <=>
    (!k. decode (slot k) = SOME k) /\
    (!m. fqc_admitted m ==> ~prim (slot (FQCInvoke m)) /\
       methods (slot (FQCInvoke m)) = fqc_source slot neutral m) /\
    (!v. fqc_walker_view v \/ v = SomLost ==> prim (slot (FQCReader v)) /\
      !i. facts (slot (FQCReader v),SONat,SOPair SOBool SONat,i) =
             SND (fqc_gate ok [FQRow v i] (fqc_row (read v i)))) /\
    prim (slot FQCProperty) /\
    !i. facts (slot FQCProperty,SONat,SOBool,i) =
          SND (fqc_gate ok [FQProperty i] (fqs_word (prop i)))
End

Triviality fqc_panel_agrees:
  fqc_environment slot decode prim methods facts neutral ok read prop /\
  (!m i. fqc_admitted m ==>
    dqr_lookup table (SUC d) (slot (FQCInvoke m),SONat,SOBool,i) = SND (sub m i)) ==>
  fqc_agrees slot (dqr_cut facts table o dqr_import (prim o FST) d)
                  (SND o fqc_route decode ok read prop sub)
Proof
  strip_tac >> fs[fqc_environment_def] >> rw[fqc_agrees_def] >>
  simp[dqr_import_def,dqr_cut_def,fqc_route_def]
QED

Triviality fqc_panel_head:
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit (SUC n) d) d q =
  dqq_worker so_terms prim methods dqq_admit (dqq_budget methods) d
     (dqr_cut facts (dqq_panels so_terms prim facts methods dqq_admit n (SUC d))) q
Proof simp[dqq_panels_def,dqr_lookup_def,LET_THM,ALOOKUP_def]
QED

(* Forgetting primitive traces yields the selected word of the actual ranked
   panel network at every rank, including rank exhaustion below completion. *)
Theorem fqc_panels:
  fqc_environment slot decode prim methods facts neutral ok read prop ==>
  !n d m i. fqc_admitted m ==>
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit n d) d
             (slot (FQCInvoke m),SONat,SOBool,i) =
  SND (fqc_stage slot decode neutral ok read prop n m i)
Proof
  strip_tac >> Induct
  >- simp[dqq_panels_def,dqr_lookup_def,ALOOKUP_def,fqc_stage_def] >>
  rpt strip_tac >> simp[fqc_panel_head] >> irule fqc_worker_erases >>
  simp[] >> conj_tac >- metis_tac[fqc_environment_def] >>
  irule fqc_panel_agrees >> metis_tac[]
QED

Theorem fqc_network_completion:
  fqc_environment slot decode prim methods facts (~a) ok read prop /\
  fq_mount read old new added lost /\
  LENGTH old < n /\ LENGTH new < n /\ LENGTH added < n ==>
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit (SUC n) d) d
             (slot (FQCInvoke FQCRoot),SONat,SOBool,ignored) =
  fqc_answer (SND (fq_exec ok read prop (fq_port a old new added lost)))
Proof
  strip_tac >> drule fqc_panels >> simp[fqc_admitted_def] >> strip_tac >>
  `!k. decode (slot k) = SOME k` by metis_tac[fqc_environment_def] >>
  drule_all fqc_source_composition >>
  disch_then (qspecl_then [`prop`,`ok`,`ignored`,`a`] mp_tac) >>
  Cases_on `fq_exec ok read prop (fq_port a old new added lost)` >> simp[]
QED

Triviality fqc_gate_word:
  !es. SND (fqc_gate ok es w) = if EVERY ok es then SOME w else NONE
Proof
  Induct >> simp[fqc_gate_cons,fqc_delay_def,fqc_prefix_def] >>
  gen_tac >> Cases_on `ok h` >> simp[]
QED

Theorem fqc_network_word:
  fqc_environment slot decode prim methods facts (~a) ok read prop /\
  fq_mount read old new added lost /\
  LENGTH old < n /\ LENGTH new < n /\ LENGTH added < n ==>
  dqr_lookup (dqq_panels so_terms prim facts methods dqq_admit (SUC n) d) d
             (slot (FQCInvoke FQCRoot),SONat,SOBool,ignored) =
  if EVERY ok (fq_demands a prop old new added lost) then SOME (fqs_word (fq_value a prop new))
  else NONE
Proof
  strip_tac >> drule fqc_panels >> simp[fqc_admitted_def] >> strip_tac >>
  `!k. decode (slot k) = SOME k` by metis_tac[fqc_environment_def] >>
  drule_all fqc_cascade >>
  disch_then (qspecl_then [`prop`,`ok`,`ignored`,`a`] mp_tac) >> simp[fqc_gate_word]
QED
