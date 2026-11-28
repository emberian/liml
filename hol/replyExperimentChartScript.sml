Theory replyExperimentChart
Ancestors
  holeFutureCertificate holeDonation holeProtocol presentationAdmission residentChecker residentCalculus
  requestTransport replyProtocolObservation dependentFrameDemand rich_list list pred_set pair arithmetic

(* Each row contains the input arity and one authored term for each output
   coordinate. Coordinates stay in telescope order, including at empty cuts. *)
Definition rch_values_def:
  rch_values ts w = MAP (rc_eval (rq_env w)) ts
End

Definition rch_run_def:
  rch_run [] w = w /\
  rch_run ((n,ts)::tail) w = rch_run tail (rch_values ts w)
End

Definition rch_check_def:
  rch_check fs n [] = T /\
  rch_check fs n ((m,ts)::tail) =
    (m = n /\ EVERY (\t. rc_decide fs (REPLICATE m RNat) t RNat) ts /\
     rch_check fs (LENGTH ts) tail)
End

Definition rch_arity_def:
  rch_arity n [] = n /\ rch_arity n ((m,ts)::tail) = rch_arity (LENGTH ts) tail
End

Definition rch_debts_def:
  rch_debts [] = [] /\
  rch_debts ((n,ts)::tail) = FLAT (MAP rc_facts ts) ++ rch_debts tail
End

Theorem rch_run_append:
  !cs w. rch_run (cs ++ more) w = rch_run more (rch_run cs w)
Proof Induct >> simp[rch_run_def] >> rpt gen_tac >> PairCases_on `h` >> simp[rch_run_def]
QED

Theorem rch_check_append:
  !cs n. rch_check fs n (cs ++ more) <=>
    rch_check fs n cs /\ rch_check fs (rch_arity n cs) more
Proof Induct >> simp[rch_check_def,rch_arity_def] >> rpt gen_tac >> PairCases_on `h` >> simp[rch_check_def,rch_arity_def,CONJ_ASSOC]
QED

Theorem rch_length:
  !cs w. LENGTH (rch_run cs w) = rch_arity (LENGTH w) cs
Proof Induct >> simp[rch_run_def,rch_arity_def] >> rpt gen_tac >> PairCases_on `h` >> simp[rch_run_def,rch_arity_def,rch_values_def]
QED

Triviality rch_context:
  !n. pa_ctxfacts (REPLICATE n RNat) = []
Proof Induct >> simp[]
QED

Triviality rch_term_transfer:
  rc_decide old (REPLICATE n RNat) t RNat ==>
    (rc_decide fresh (REPLICATE n RNat) t RNat <=> set (rc_facts t) SUBSET set fresh)
Proof metis_tac[SIMP_RULE (srw_ss()) [rch_context,pa_manifest_def]
  (Q.INST [`G` |-> `REPLICATE n RNat`,`A` |-> `RNat`] pa_decide_transfer)]
QED

Theorem rch_recut:
  !cs n. rch_check old n cs ==> (rch_check fresh n cs <=> set (rch_debts cs) SUBSET set fresh)
Proof
  Induct >> simp[rch_check_def,rch_debts_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[rch_check_def,rch_debts_def,EVERY_MEM,SUBSET_DEF,MEM_FLAT,MEM_MAP] >>
  metis_tac[REWRITE_RULE[SUBSET_DEF] rch_term_transfer]
QED

Theorem rch_repair:
  rch_check old n cs ==>
    (rch_check (gift ++ fresh) n cs <=> set (df_missing fresh (rch_debts cs)) SUBSET set gift)
Proof
  strip_tac >> first_assum (fn th => rewrite_tac[MATCH_MP (SPEC_ALL rch_recut) th]) >>
  simp[SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

(* Substitute the tuple into the experiment, including under local Lets.
   The flat program computes all surviving values. The itinerary separately
   retains all the evidence needed for strict evaluation of every chart. *)
Definition rch_flat_def:
  rch_flat n [] = GENLIST RVar n /\
  rch_flat n ((m,ts)::tail) = MAP (hp_term ts) (rch_flat (LENGTH ts) tail)
End

Triviality rch_el:
  !w i. i < LENGTH w ==> rq_env w i = EL i w
Proof Induct >> simp[] >> Cases_on `i` >> simp[rq_env_def]
QED

Theorem rch_unit:
  rch_values (GENLIST RVar (LENGTH w)) w = w
Proof simp[rch_values_def,LIST_EQ_REWRITE,EL_MAP,EL_GENLIST,rch_el]
QED

Theorem rch_values_compose:
  rch_values (MAP (hp_term t) s) w = rch_values s (rch_values t w)
Proof Induct_on `s` >> fs[rch_values_def]
QED

Theorem rch_fusion:
  !cs w. rch_values (rch_flat (LENGTH w) cs) w = rch_run cs w
Proof
  Induct >> simp[rch_flat_def,rch_run_def,rch_unit] >> rpt gen_tac >> PairCases_on `h` >>
  simp[rch_flat_def,rch_run_def,rch_values_compose] >>
  metis_tac[rch_values_def,LENGTH_MAP]
QED

Definition rch_slots_def:
  rch_slots n cs slots = MAP (hp_term (rch_flat n cs)) slots
End

Theorem rch_projection:
  LENGTH w = n ==>
  rch_values (rch_slots n cs slots) w = rch_values slots (rch_run cs w)
Proof strip_tac >> gvs[rch_slots_def,rch_values_compose,rch_fusion]
QED

Theorem rch_screen:
  LENGTH w = n ==>
  hfc_view G env p (rch_slots n cs slots) w = hfc_view G env p slots (rch_run cs w) /\
  hfc_screen G env p (rch_slots n cs slots) w cut = hfc_screen G env p slots (rch_run cs w) cut
Proof simp[hfc_actual_screen,hfc_view_def,GSYM rch_values_def,rch_projection]
QED

Theorem rch_keep_uniform:
  (!z. LENGTH z = rch_arity n cs ==> hd_residue base (hfc_view G env p slots z) = d) /\ LENGTH w = n ==>
  hfc_screen G env p (rch_slots n cs slots) w (gift ++ base) = rpo_at gift d
Proof simp[hfc_actual_screen,hd_donation] >> metis_tac[rch_length,rch_screen]
QED

Theorem rch_lift_separator:
  LENGTH l = n /\ LENGTH r = n ==>
  (hfc_split n G env p (rch_slots n cs slots) base l r gift ls rs <=>
   hfc_split (rch_arity n cs) G env p slots base (rch_run cs l) (rch_run cs r) gift ls rs)
Proof strip_tac >> simp[hfc_split_def,LET_THM,rch_screen,rch_length]
QED
(* Formation asks each component for a natural result under the evidence
   declared by that component. A new map may be formed before the
   custodian possesses those grants. *)
Definition rch_formed_def:
  rch_formed n [] = T /\
  rch_formed n ((m,ts)::tail) =
    (m = n /\ EVERY (\t. rc_decide (rc_facts t) (REPLICATE m RNat) t RNat) ts /\
     rch_formed (LENGTH ts) tail)
End

Triviality rch_term_at_cut:
  rc_decide fs (REPLICATE n RNat) t RNat <=>
    rc_decide (rc_facts t) (REPLICATE n RNat) t RNat /\ set (rc_facts t) SUBSET set fs
Proof metis_tac[rch_term_transfer,SUBSET_REFL]
QED

Theorem rch_formed_exact:
  !cs n. rch_check fs n cs <=> rch_formed n cs /\ set (rch_debts cs) SUBSET set fs
Proof
  Induct >> simp[rch_check_def,rch_formed_def,rch_debts_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[rch_check_def,rch_formed_def,rch_debts_def,EVERY_MEM,
    SUBSET_DEF,MEM_FLAT,MEM_MAP] >> metis_tac[REWRITE_RULE[SUBSET_DEF] rch_term_at_cut]
QED

Theorem rch_newborn_repair:
  rch_formed n cs ==>
    (rch_check (gift ++ fs) n cs <=> set (df_missing fs (rch_debts cs)) SUBSET set gift)
Proof
  strip_tac >> rewrite_tac[rch_formed_exact,GSYM df_missing_least,df_missing_empty] >> simp[]
QED
