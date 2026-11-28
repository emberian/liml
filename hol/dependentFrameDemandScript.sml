Theory dependentFrameDemand
Ancestors
  presentationAdmission residentReduction residentChecker residentConvertedReduction
  residentConvertedTyping residentCalculus requestTransport requestGrowthExtension
  list rich_list arithmetic pred_set pair

(* A frame quotes the presentation manifest in its established source order.
   Literal evidence in a discarded let argument or inside a seal still
   contributes to admission of the original source. *)
Definition df_term_facts_def:
  df_term_facts t = rc_facts t
End

Definition df_type_facts_def:
  df_type_facts A = pa_tyfacts A
End

Definition df_context_facts_def:
  df_context_facts G = pa_ctxfacts G
End

Definition df_judgment_facts_def:
  df_judgment_facts G t A = pa_manifest G t A
End

Theorem df_term_support:
  rc_supported (rc_admits fs) t <=> set (df_term_facts t) SUBSET set fs
Proof simp[df_term_facts_def,pa_supported_list]
QED

Theorem df_type_support:
  cv_supported_type (rc_admits fs) A <=> set (df_type_facts A) SUBSET set fs
Proof Cases_on `A` >> simp[df_type_facts_def,pa_supported_list]
QED

Theorem df_context_support:
  !G. EVERY (cv_supported_type (rc_admits fs)) G <=>
      set (df_context_facts G) SUBSET set fs
Proof Induct >> simp[df_context_facts_def,df_type_support,df_type_facts_def]
QED

(* nub keeps the last occurrence of each fact in the manifest. Filtering
   an admission table with duplicates or a different order gives the same
   request as long as it admits the same facts. *)
Definition df_missing_def:
  df_missing (fs : (num # num # num) list) demands =
    FILTER (\f. ~MEM f fs) (nub demands)
End

Definition df_enrich_def:
  df_enrich fs demands = df_missing fs demands ++ fs
End

Theorem df_missing_mem:
  MEM f (df_missing fs ds) <=> MEM f ds /\ ~MEM f fs
Proof simp[df_missing_def,MEM_FILTER,MEM_nub] >> metis_tac[]
QED

Theorem df_missing_distinct:
  ALL_DISTINCT (df_missing fs ds)
Proof simp[df_missing_def,FILTER_ALL_DISTINCT]
QED

Theorem df_missing_empty:
  df_missing fs ds = [] <=> set ds SUBSET set fs
Proof simp[df_missing_def,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF,MEM_nub]
QED

Theorem df_missing_at_repair:
  df_missing (offers ++ fs) ds = FILTER (\f. ~MEM f offers) (df_missing fs ds)
Proof
  simp[df_missing_def,FILTER_FILTER,MEM_APPEND] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >> metis_tac[]
QED

(* A covering donation may include noise or duplicate triples. Every
   covering donation must contain the whole computed request. *)
Theorem df_missing_least:
  (df_missing (offers ++ fs) ds = []) <=>
  set (df_missing fs ds) SUBSET set offers
Proof simp[df_missing_empty,SUBSET_DEF,df_missing_mem] >> metis_tac[]
QED

Theorem df_enrich_sufficient:
  df_missing (df_enrich fs ds) ds = []
Proof simp[df_enrich_def,df_missing_least]
QED

Theorem df_minimum_cardinality:
  df_missing (offers ++ fs) ds = [] ==> LENGTH (df_missing fs ds) <= LENGTH offers
Proof
  simp[df_missing_least] >> strip_tac >>
  `CARD (set (df_missing fs ds)) <= CARD (set offers)`
    by metis_tac[CARD_SUBSET,FINITE_LIST_TO_SET] >>
  `CARD (set (df_missing fs ds)) = LENGTH (df_missing fs ds)`
    by metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET,df_missing_distinct] >>
  `CARD (set offers) <= LENGTH offers` by metis_tac[CARD_LIST_TO_SET] >>
  decide_tac
QED

Theorem df_judgment_recheck:
  cv_decide old G t A ==>
  (cv_decide fs G t A <=> df_missing fs (df_judgment_facts G t A) = [])
Proof
  strip_tac >> drule cv_cut_recheck >> disch_then (qspec_then `fs` mp_tac) >>
  simp[df_missing_empty,df_judgment_facts_def,pa_manifest_def,
       df_term_support,df_type_support,df_context_support,
       df_term_facts_def,df_type_facts_def,df_context_facts_def] >>
  metis_tac[]
QED

(* Test the converted typing judgment in its own complete manifest. This
   terminates for arbitrary input, including an untypable open term. *)
Definition df_shape_def:
  df_shape G t A <=> cv_decide (df_judgment_facts G t A) G t A
End

Theorem df_decide_exact:
  cv_decide fs G t A <=>
  df_shape G t A /\ df_missing fs (df_judgment_facts G t A) = []
Proof
  simp[df_shape_def] >>
  `df_missing (df_judgment_facts G t A) (df_judgment_facts G t A) = []`
    by simp[df_missing_empty] >>
  metis_tac[df_judgment_recheck]
QED

Theorem df_decide_after_donation:
  cv_decide (offers ++ fs) G t A <=>
  df_shape G t A /\ set (df_missing fs (df_judgment_facts G t A)) SUBSET set offers
Proof simp[df_decide_exact,df_missing_least]
QED

Theorem df_enrich_decide:
  cv_decide (df_enrich fs (df_judgment_facts G t A)) G t A <=> df_shape G t A
Proof simp[df_decide_exact,df_enrich_sufficient]
QED

Theorem df_shape_possible:
  df_shape G t A <=> ?fs. cv_decide fs G t A
Proof metis_tac[df_decide_exact,df_shape_def]
QED

(* Free occurrences are measured on captured source. A let RHS can have
   a ground obligation even if evaluating the let discards its result. *)
Definition df_occurs_def:
  (df_occurs (RVar j) i <=> j = i) /\
  (df_occurs (RLit n) i <=> F) /\
  (df_occurs (RKnown r q p) i <=> F) /\
  (df_occurs (RAdd a b) i <=> df_occurs a i \/ df_occurs b i) /\
  (df_occurs (RLet a b) i <=> df_occurs a i \/ df_occurs b (SUC i)) /\
  (df_occurs (RSeal r q p) i <=> df_occurs r i \/ df_occurs q i \/ df_occurs p i)
End

Definition df_type_occurs_def:
  (df_type_occurs RNat i <=> F) /\
  (df_type_occurs (RGround r q) i <=> df_occurs r i \/ df_occurs q i)
End

Triviality df_lift_reads:
  (?k. df_occurs t k /\ MEM fact (rc_facts (rc_lift s k))) <=>
  ?i. df_occurs t (SUC i) /\ MEM fact (rc_facts (s i))
Proof
  eq_tac >> strip_tac
  >- (Cases_on `k` >> fs[] >> metis_tac[]) >>
  qexists_tac `SUC i` >> simp[]
QED

Theorem df_substitution_facts:
  !t s fact. MEM fact (rc_facts (rc_sub s t)) <=>
    MEM fact (rc_facts t) \/
    ?i. df_occurs t i /\ MEM fact (rc_facts (s i))
Proof
  Induct >> simp[df_occurs_def,MEM_APPEND,df_lift_reads] >> metis_tac[]
QED

Triviality df_type_substitution_facts:
  MEM fact (pa_tyfacts (rc_tsub s A)) <=>
  MEM fact (pa_tyfacts A) \/
  ?i. df_type_occurs A i /\ MEM fact (rc_facts (s i))
Proof
  Cases_on `A` >> simp[df_substitution_facts,df_type_occurs_def,MEM_APPEND] >>
  metis_tac[]
QED

(* The destination telescope has its own premises. A substituted term or
   result type adds a binding's facts precisely where that binding occurs. *)
Theorem df_missing_substitution:
  MEM fact (df_missing fs (pa_manifest D (rc_sub s t) (rc_tsub s A))) <=>
  ~MEM fact fs /\
    (MEM fact (pa_manifest D t A) \/
     ?i. (df_occurs t i \/ df_type_occurs A i) /\ MEM fact (rc_facts (s i)))
Proof
  simp[df_missing_def,MEM_FILTER,MEM_nub,pa_manifest_def,
       df_substitution_facts,df_type_substitution_facts,MEM_APPEND] >>
  metis_tac[]
QED

Theorem df_renaming_manifest:
  pa_manifest D (rc_ren f t) (rc_tren f A) = pa_manifest D t A
Proof Cases_on `A` >> simp[pa_manifest_def]
QED

(* The warrant and reply ground types both mention the same key. Each
   occurrence contributes its facts in source order. *)
Theorem df_request_context_facts:
  pa_ctxfacts (rq_context key vs) = rc_facts key ++ rc_facts key
Proof
  `pa_ctxfacts (MAP (K RNat) vs) = []` by (Induct_on `vs` >> simp[]) >>
  simp[rq_context_def]
QED

(* Rows are already projected to the callbacks this mode can inspect.
   Their clock words contribute no ground syntax facts. *)
Definition df_request_facts_def:
  df_request_facts l r B (rows : (bool list # rc_term) list) =
    df_term_facts l ++ df_term_facts r ++ df_type_facts B ++
    FLAT (MAP (df_term_facts o SND) rows)
End

Theorem df_request_support:
  df_missing fs (df_request_facts l r B rows) = [] <=>
    rc_supported (rc_admits fs) l /\ rc_supported (rc_admits fs) r /\
    cv_supported_type (rc_admits fs) B /\
    EVERY (\row. rc_supported (rc_admits fs) (SND row)) rows
Proof
  simp[df_missing_empty,df_request_facts_def,df_term_support,df_type_support,
       SUBSET_DEF,MEM_FLAT,MEM_MAP,EVERY_MEM] >> metis_tac[]
QED

Theorem df_request_self_support:
  let fs = df_request_facts l r B rows in
    rc_supported (rc_admits fs) l /\ rc_supported (rc_admits fs) r /\
    cv_supported_type (rc_admits fs) B /\
    EVERY (\row. rc_supported (rc_admits fs) (SND row)) rows
Proof simp[LET_THM,GSYM df_request_support,df_missing_empty]
QED

Theorem df_request_family_demands:
  rg_family_demands fs l r B named_rows <=>
    df_missing fs (df_request_facts l r B (MAP SND named_rows)) = []
Proof simp[rg_family_demands_def,df_request_support,EVERY_MAP]
QED

Theorem df_request_wft:
  cv_wft (rc_admits fs) (rq_context l vs) B <=>
  cv_wft (rc_admits (df_request_facts l r B rows)) (rq_context l vs) B /\
  df_missing fs (df_type_facts B) = []
Proof
  simp[df_missing_empty,GSYM df_type_support] >>
  mp_tac (SIMP_RULE (srw_ss()) [LET_THM] df_request_self_support) >>
  metis_tac[cv_type_recheck]
QED

Theorem df_request_body_shape:
  MEM row rows ==>
  (cv_decide (df_request_facts l r B rows) (rq_context l vs) (SND row) B <=>
   df_shape (rq_context l vs) (SND row) B)
Proof
  strip_tac >> simp[df_decide_exact,df_missing_empty,df_judgment_facts_def,
    pa_manifest_def,df_request_context_facts,df_request_facts_def,df_term_facts_def,
    df_type_facts_def,SUBSET_DEF,MEM_FLAT,MEM_MAP] >>
  metis_tac[]
QED
