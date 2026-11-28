Theory frontierForcing
Ancestors
  frontierReplay frontierContinuity frontierPasting frontierSequence frontierObservation
  arithmetic list option pair pred_set sum

(* Which observations can a cut retain while establishing a result across
   all counterfactual continuations? A retained key contributes positive
   knowledge when the archive carries some evidence there. *)
Definition afv_keep_def:
  afv_keep archive keys other <=> afc_le (afc_restrict archive keys) other
End

Definition afv_force_def:
  afv_force legal step archive keys s post <=>
    !other t r. legal other /\ afv_keep archive keys other /\
                afs_finish step other s t r ==> post t r
End

Definition afv_bad_def:
  afv_bad step s post t <=>
    ?other r. afs_finish step other s t r /\ ~post t r
End

Definition afv_blocks_def:
  afv_blocks archive keys t <=>
    ?q a b. q IN keys /\ archive q = SOME a /\ MEM (q,b) t /\ a <> b
End

(* No independence is assumed of the legal cuts. Even a different key
   linked by an invariant may serve as a certificate against a bad run. *)
Theorem afv_legal_certificates:
  afv_force legal step archive keys s post <=>
    !other t r. legal other /\ afs_finish step other s t r /\ ~post t r ==>
      ?q a. q IN keys /\ archive q = SOME a /\ other q <> SOME a
Proof
  simp[afv_force_def,afv_keep_def,afc_restrict_le_iff] >> metis_tac[]
QED

(* A proposed protection can realize an otherwise feasible tape exactly
   when its actual historical answers and the tape have no conflict. *)
Theorem afv_possible:
  afs_finish step witness s t r ==>
    ((?other. afv_keep archive keys other /\ afs_finish step other s t r) <=>
     ~afv_blocks archive keys t)
Proof
  rw[afs_finish_def] >> eq_tac
  >- (simp[afv_keep_def,afc_restrict_le_iff,afv_blocks_def,af_run_def,af_valid_mem] >>
      metis_tac[SOME_11]) >>
  strip_tac >>
  qexists_tac `fp_overlay (afc_restrict archive keys) witness` >> conj_tac
  >- rw[afv_keep_def,afc_restrict_le_iff,afc_restrict_def,fp_overlay_def] >>
  qexists_tac `u` >> fs[af_run_def,af_valid_mem,afv_blocks_def] >>
  rw[afc_restrict_def,fp_overlay_def] >> BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

(* The full blocker criterion. Bad traces are quantified over all actual
   alternative control paths and may contain entirely different queries. *)
Theorem afv_forcing_by_blockers:
  afv_force (λ_. T) step archive keys s post <=>
    !t. afv_bad step s post t ==> afv_blocks archive keys t
Proof
  simp[afv_force_def,afv_bad_def] >> metis_tac[afv_possible]
QED

Triviality afv_unique_finish:
  afs_finish step db s t r /\ afs_finish step db s t' r' ==> t = t' /\ r = r'
Proof
  metis_tac[fo_unique,fo_terminal_run,afs_finish_def]
QED

Theorem afv_own_trace_suffices:
  afs_finish step archive s t r /\ post t r ==>
    afv_force legal step archive (af_reads t) s post
Proof
  rw[afs_finish_def,afv_force_def,afv_keep_def,afc_restrict_le_iff] >>
  `af_run step other s t u` by
    (fs[af_run_def,af_valid_mem,af_read_mem] >> metis_tac[]) >>
  metis_tac[afv_unique_finish,afs_finish_def]
QED

(* Positive evidence at either address forces this result. In the archived
   run the first answer is true, so the second demand is never issued.
   Its answer nevertheless certifies the result across other possible
   executions that do issue it. Consequently there is no least observable
   support, even though the least exact transcript support exists. *)
Datatype:
  afv_control = AFVFirst | AFVSecond | AFVAnswer bool
End

Definition afv_or_def:
  afv_or AFVFirst = INR (F, λb. if b then AFVAnswer T else AFVSecond) /\
  afv_or AFVSecond = INR (T, AFVAnswer) /\
  afv_or (AFVAnswer b) = INL b
End

Theorem afv_answer[local]:
  afs_finish afv_or db (AFVAnswer b) t v <=> t = [] /\ b = v
Proof
  Cases_on `t` >> simp[afv_or_def] >> PairCases_on `h` >>
  simp[afs_finish_cons,af_next_def,afv_or_def]
QED

Theorem afv_second[local]:
  (?t. afs_finish afv_or db AFVSecond t F) <=> db T = SOME F
Proof
  eq_tac
  >- (strip_tac >> Cases_on `t` >> fs[afv_or_def] >> PairCases_on `h` >>
      fs[afs_finish_cons,af_next_def,afv_or_def,afv_answer] >>
      Cases_on `h0` >> gvs[]) >>
  strip_tac >> qexists_tac `[(T,F)]` >> simp[afs_finish_cons,af_next_def,afv_or_def]
QED

Theorem afv_or_failure:
  (?t. afs_finish afv_or db AFVFirst t F) <=> db F = SOME F /\ db T = SOME F
Proof
  eq_tac
  >- (strip_tac >> Cases_on `t` >> fs[afv_or_def] >> PairCases_on `h` >>
      fs[afs_finish_cons,af_next_def,afv_or_def] >>
      Cases_on `h0` >> Cases_on `h1` >> gvs[afv_answer] >> metis_tac[afv_second]) >>
  strip_tac >> qexists_tac `[(F,F);(T,F)]` >>
  simp[afs_finish_cons,af_next_def,afv_or_def]
QED

Theorem afv_or_certificates:
  afv_force (λ_. T) afv_or (λ_. SOME T) keys AFVFirst (λt r. r) <=>
    F IN keys \/ T IN keys
Proof
  simp[afv_force_def,afv_keep_def,afc_restrict_le_iff] >> eq_tac
  >- (strip_tac >> CCONTR_TAC >> fs[] >>
      `!q. ~(q IN keys)` by (gen_tac >> Cases_on `q` >> simp[]) >>
      `?t. afs_finish afv_or (λ_. SOME F) AFVFirst t F` by simp[afv_or_failure] >>
      metis_tac[]) >>
  strip_tac >> rpt gen_tac >> strip_tac >> Cases_on `r` >> simp[] >>
  metis_tac[afv_or_failure,SOME_11,boolTheory.TRUTH]
QED

Theorem afv_no_least_observable_support:
  ~?least. afv_force (λ_. T) afv_or (λ_. SOME T) least AFVFirst (λt r. r) /\
    !keys. afv_force (λ_. T) afv_or (λ_. SOME T) keys AFVFirst (λt r. r) ==>
           least SUBSET keys
Proof
  pure_rewrite_tac[afv_or_certificates] >> strip_tac >>
  `least SUBSET {F}` by (qpat_x_assum `!keys. _` (qspec_then `{F}` mp_tac) >> simp[]) >>
  `least SUBSET {T}` by (qpat_x_assum `!keys. _` (qspec_then `{T}` mp_tac) >> simp[]) >>
  fs[SUBSET_DEF] >> metis_tac[]
QED
