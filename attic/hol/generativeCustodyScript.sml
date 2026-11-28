Theory generativeCustody
Ancestors dependentFrameDemand rich_list list option pair combin pred_set

(* The host pins its owner ticket, complete issued offer, receiving selection
   and independent reply. Its authentication predicate accounts for the named
   donor and rule, private recall, proof replay, and a still-current owner. *)
Datatype:
  gcu_cut = GCSelection 'a (num list) 'b num
End

Datatype:
  gcu_receipt = GCReceipt 'a (num # num # num) 'b
End

Definition gcu_bound_def[simp]:
  gcu_bound (GCReceipt bound fact proof) = bound
End

Definition gcu_fact_def[simp]:
  gcu_fact (GCReceipt bound fact proof) = fact
End

Definition gcu_eligible_def[simp]:
  gcu_eligible auth cut (GCReceipt bound fact proof) <=>
    bound = cut /\ auth cut fact proof
End

Definition gcu_paid_def:
  gcu_paid auth cut rs = MAP gcu_fact (FILTER (gcu_eligible auth cut) rs)
End

Definition gcu_facts_def:
  gcu_facts auth cut standing rs = standing ++ gcu_paid auth cut rs
End

Definition gcu_quote_def:
  gcu_quote auth cut standing rs ds = df_missing (gcu_facts auth cut standing rs) ds
End

Theorem gcu_paid_mem:
  MEM f (gcu_paid auth cut rs) <=>
  ?proof. MEM (GCReceipt cut f proof) rs /\ auth cut f proof
Proof
  simp[gcu_paid_def,MEM_MAP,MEM_FILTER] >> eq_tac >> strip_tac
  >- (Cases_on `y` >> gvs[] >> metis_tac[]) >>
  qexists_tac `GCReceipt cut f proof` >> simp[]
QED

Theorem gcu_quote_mem:
  MEM f (gcu_quote auth cut standing rs ds) <=>
  MEM f ds /\ ~MEM f standing /\ ~MEM f (gcu_paid auth cut rs)
Proof simp[gcu_quote_def,df_missing_mem,gcu_facts_def] >> metis_tac[]
QED

Theorem gcu_paid_append[simp]:
  gcu_paid auth cut (xs ++ ys) = gcu_paid auth cut xs ++ gcu_paid auth cut ys
Proof simp[gcu_paid_def,FILTER_APPEND_DISTRIB,MAP_APPEND]
QED

Theorem gcu_no_migration:
  old <> fresh /\ EVERY (λr. gcu_bound r = old) rs ==>
  gcu_paid auth fresh (rs ++ extras) = gcu_paid auth fresh extras
Proof
  strip_tac >> `!f. ~MEM f (gcu_paid auth fresh rs)` by
    (simp[gcu_paid_mem] >> fs[EVERY_MEM] >> metis_tac[gcu_bound_def]) >>
  Cases_on `gcu_paid auth fresh rs` >> gvs[] >> metis_tac[MEM]
QED

(* Split the new quote into survivors of the old quote and facts whose last
   source of support has disappeared. Filter the original canonical order
   once: concatenating the two sublists would interleave them incorrectly. *)
Definition gcu_uncovered_def:
  gcu_uncovered standing paid f <=> ~MEM f standing /\ ~MEM f paid
End

(* A new callback can introduce previously unrequested triples as well as
   lose old financing. Compute these three change lists from the two cuts,
   then emit their union in the new manifest's native order. *)
Definition gcu_reselect_def:
  gcu_reselect auth old os ors oldds fresh ns nrs newds =
    let oldfacts = gcu_facts auth old os ors; newfacts = gcu_facts auth fresh ns nrs;
        carried = FILTER (λf. ~MEM f newfacts) (gcu_quote auth old os ors oldds);
        introduced = FILTER (λf. ~MEM f newfacts) (df_missing oldds newds);
        reopened = FILTER (λf. MEM f oldds) (df_missing newfacts oldfacts)
    in FILTER (λf. MEM f carried \/ MEM f introduced \/ MEM f reopened) (nub newds)
End

Definition gcu_delta_def:
  gcu_delta auth old os ors fresh ns nrs ds =
    gcu_reselect auth old os ors ds fresh ns nrs ds
End

Triviality gcu_filter_cong:
  !xs. (!x. MEM x xs ==> (P x <=> Q x)) ==> FILTER P xs = FILTER Q xs
Proof Induct >> simp[] >> rw[] >> metis_tac[]
QED

Theorem gcu_reselect_exact:
  gcu_reselect auth old os ors oldds fresh ns nrs newds =
  gcu_quote auth fresh ns nrs newds
Proof
  simp[gcu_reselect_def,gcu_quote_def,df_missing_def,LET_THM] >>
  irule gcu_filter_cong >> simp[MEM_FILTER,MEM_nub] >> metis_tac[]
QED

Theorem gcu_delta_exact:
  gcu_delta auth old os ors fresh ns nrs ds = gcu_quote auth fresh ns nrs ds
Proof simp[gcu_delta_def,gcu_reselect_exact]
QED

(* Once the old callback was fully funded, the new callback needs
   replacements only for newly requested triples and the part of its old
   financing that lapsed. The same grants may cover both sets. *)
Theorem gcu_reselect_from_completed:
  gcu_quote auth old os ors oldds = [] ==>
  (gcu_reselect auth old os ors oldds fresh ns nrs newds = [] <=>
     EVERY (λf. MEM f (gcu_facts auth fresh ns nrs)) (df_missing oldds newds) /\
     !f. MEM f (df_missing (gcu_facts auth fresh ns nrs) (gcu_facts auth old os ors)) ==>
         ~(MEM f oldds /\ MEM f newds))
Proof
  simp[gcu_reselect_exact,gcu_quote_def,df_missing_empty,EVERY_MEM,SUBSET_DEF,df_missing_mem] >>
  metis_tac[]
QED

Theorem gcu_delta_distinct:
  ALL_DISTINCT (gcu_delta auth old os ors fresh ns nrs ds)
Proof simp[gcu_delta_exact,gcu_quote_def,df_missing_distinct]
QED

(* The classes are disjoint. A fact financed by both standing grounds and
   receipts belongs to the standing class, as in the host's explanation. *)
Datatype:
  gcu_loss = GCUnpaid | GCStandingLapsed | GCProofLapsed
End

Definition gcu_class_def:
  gcu_class auth old os ors f =
    if MEM f os then GCStandingLapsed else
    if MEM f (gcu_paid auth old ors) then GCProofLapsed else GCUnpaid
End

Theorem gcu_loss_classes:
  (MEM f (gcu_delta auth old os ors fresh ns nrs ds) /\
   gcu_class auth old os ors f = GCUnpaid <=>
   MEM f (gcu_quote auth old os ors ds) /\ gcu_uncovered ns (gcu_paid auth fresh nrs) f) /\
  (MEM f (gcu_delta auth old os ors fresh ns nrs ds) /\
   gcu_class auth old os ors f = GCStandingLapsed <=>
   MEM f ds /\ MEM f os /\ gcu_uncovered ns (gcu_paid auth fresh nrs) f) /\
  (MEM f (gcu_delta auth old os ors fresh ns nrs ds) /\
   gcu_class auth old os ors f = GCProofLapsed <=>
   MEM f ds /\ ~MEM f os /\
   (?proof. MEM (GCReceipt old f proof) ors /\ auth old f proof) /\
   gcu_uncovered ns (gcu_paid auth fresh nrs) f)
Proof simp[gcu_delta_exact,gcu_quote_mem,gcu_class_def,gcu_uncovered_def,gcu_paid_mem] >>
  rw[] >> metis_tac[]
QED

(* Losing one donor changes the quote only for facts it alone supplied.
   Any remaining accepted receipt for the same triple keeps that debt paid. *)
Theorem gcu_retire_batch:
  MEM f (gcu_quote auth s standing kept ds) /\
  ~MEM f (gcu_quote auth s standing (retired ++ kept) ds) <=>
  MEM f ds /\ ~MEM f standing /\ ~MEM f (gcu_paid auth s kept) /\
  MEM f (gcu_paid auth s retired)
Proof simp[gcu_quote_mem] >> metis_tac[]
QED

Theorem gcu_partial_replacement:
  gcu_quote auth s (standing ++ grants) (rs ++ more) ds =
    FILTER (gcu_uncovered grants (gcu_paid auth s more))
           (gcu_quote auth s standing rs ds)
Proof
  simp[gcu_quote_def,df_missing_def,gcu_facts_def,FILTER_FILTER,gcu_uncovered_def] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> metis_tac[]
QED

Theorem gcu_replacement_exact:
  gcu_quote auth s (standing ++ grants) (rs ++ more) ds = [] <=>
  !f. MEM f (gcu_quote auth s standing rs ds) ==>
      MEM f grants \/ ?proof. MEM (GCReceipt s f proof) more /\ auth s f proof
Proof simp[gcu_partial_replacement,FILTER_EQ_NIL,EVERY_MEM,gcu_uncovered_def,gcu_paid_mem] >>
  metis_tac[]
QED

Theorem gcu_restored_without_receipts:
  old <> fresh /\ EVERY (λr. gcu_bound r = old) ors ==>
  (gcu_quote auth fresh ns ors ds = [] <=> EVERY (λf. MEM f ns) ds)
Proof
  strip_tac >> `gcu_paid auth fresh (ors ++ []) = gcu_paid auth fresh []`
    by metis_tac[gcu_no_migration] >>
  fs[gcu_quote_def,gcu_facts_def,gcu_paid_def,df_missing_empty,EVERY_MEM,SUBSET_DEF]
QED

Datatype:
  gcu_reason = GCStanding | GCProof 'a | GCMissing
End

(* Receipts arrive in ledger order. Search backwards so the newest
   eligible receipt supplies the proof when several prove the same fact. *)
Definition gcu_pays_def:
  gcu_pays auth scope fact r <=>
    gcu_eligible auth scope r /\ gcu_fact r = fact
End

Definition gcu_reason_for_def:
  gcu_reason_for auth scope standing rs fact =
    if MEM fact standing then GCStanding
    else case FIND (gcu_pays auth scope fact) (REVERSE rs) of
      NONE => GCMissing | SOME r => GCProof r
End

Definition gcu_explain_def:
  gcu_explain auth scope standing rs ds =
    MAP (λf. (f,gcu_reason_for auth scope standing rs f)) (nub ds)
End

Triviality gcu_find_none:
  !xs. FIND P xs = NONE <=> EVERY (λr. ~P r) xs
Proof Induct >> simp[FIND_thm] >> rw[]
QED

Triviality gcu_find_some:
  !xs. FIND P xs = SOME r ==> MEM r xs /\ P r
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Triviality gcu_find_append:
  !xs ys. FIND P (xs ++ ys) =
    case FIND P xs of NONE => FIND P ys | SOME r => SOME r
Proof Induct >> simp[FIND_thm] >> rw[]
QED

Theorem gcu_reason_standing:
  gcu_reason_for auth scope standing rs f = GCStanding <=> MEM f standing
Proof simp[gcu_reason_for_def] >> rw[] >> BasicProvers.every_case_tac >> simp[]
QED

Theorem gcu_reason_missing:
  gcu_reason_for auth scope standing rs f = GCMissing <=>
  ~MEM f (gcu_facts auth scope standing rs)
Proof
  simp[gcu_reason_for_def,gcu_facts_def,gcu_paid_def,MEM_MAP,MEM_FILTER,
       AllCaseEqs(),gcu_find_none,EVERY_MEM,gcu_pays_def] >>
  rw[] >> metis_tac[]
QED

Theorem gcu_reason_proof:
  gcu_reason_for auth scope standing rs f = GCProof (GCReceipt bound paid evidence) ==>
  ~MEM f standing /\ MEM (GCReceipt bound paid evidence) rs /\
  bound = scope /\ paid = f /\ auth scope f evidence
Proof
  simp[gcu_reason_for_def, AllCaseEqs()] >> rw[] >>
  imp_res_tac gcu_find_some >> gvs[gcu_pays_def,gcu_eligible_def,gcu_fact_def]
QED

Theorem gcu_latest_proof:
  ~MEM f standing /\ gcu_pays auth scope f r /\
  EVERY (λlater. ~gcu_pays auth scope f later) tail ==>
  gcu_reason_for auth scope standing (earlier ++ r::tail) f = GCProof r
Proof
  rw[gcu_reason_for_def,REVERSE_APPEND,Excl "APPEND_ASSOC",GSYM APPEND_ASSOC,gcu_find_append] >>
  `FIND (gcu_pays auth scope f) (REVERSE tail) = NONE` by
    simp[gcu_find_none,EVERY_MEM] >>
  simp[FIND_thm]
QED

Theorem gcu_explain_mem:
  MEM (f,why) (gcu_explain auth scope standing rs ds) <=>
  MEM f ds /\ why = gcu_reason_for auth scope standing rs f
Proof simp[gcu_explain_def,MEM_MAP,MEM_nub] >> metis_tac[]
QED

Theorem gcu_explain_manifest:
  MAP FST (gcu_explain auth scope standing rs ds) = nub ds
Proof simp[gcu_explain_def,MAP_MAP_o,o_DEF]
QED

Theorem gcu_explain_missing:
  MAP FST (FILTER (λentry. SND entry = GCMissing)
             (gcu_explain auth scope standing rs ds)) =
  gcu_quote auth scope standing rs ds
Proof
  simp[gcu_explain_def,gcu_quote_def,df_missing_def,FILTER_MAP,MAP_MAP_o,o_DEF,gcu_reason_missing]
QED
