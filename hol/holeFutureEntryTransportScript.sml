Theory holeFutureEntryTransport
Ancestors
  holeFutureCertificate dependentFrameDemand residentConvertedReduction
  residentChecker residentCalculus requestTransport replyProtocol list pred_set

(* Evaluate each captured type against the lexical tail that was in scope
   when it was formed. A grounded local contributes the actual witnessed
   triple, even if the remainder of the protocol never inspects its value. *)
Definition hfc_local_facts_def:
  hfc_local_facts [] vs = [] /\
  hfc_local_facts (A::G) [] = [] /\
  hfc_local_facts (A::G) (v::vs) = rp_field_facts vs A v ++ hfc_local_facts G vs
End

Theorem hfc_locals_manifest:
  !G vs. hfc_locals base G vs <=>
    LENGTH G = LENGTH vs /\ set (hfc_local_facts G vs) SUBSET set base
Proof
  Induct >> Cases_on `vs` >> simp[hfc_local_facts_def,hfc_locals_def] >>
  Cases_on `h'` >> simp[rc_admits_def] >> metis_tac[]
QED

Theorem hfc_enter_recheck:
  hfc_enter n G vs p slots base ==>
  (hfc_enter n G vs p slots fresh <=>
   set (df_context_facts G ++ hfc_local_facts G vs) SUBSET set fresh)
Proof
  simp[hfc_enter_def,hfc_locals_manifest] >> rpt strip_tac >>
  metis_tac[cv_telescope_recheck,df_context_support]
QED

Theorem hfc_enter_grow:
  hfc_enter n G vs p slots base ==> hfc_enter n G vs p slots (gift ++ base)
Proof
  strip_tac >> drule hfc_enter_recheck >> strip_tac >>
  fs[SUBSET_DEF] >> metis_tac[MEM_APPEND]
QED
