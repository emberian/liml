Theory scopedObserverOffer
Ancestors scopedInteractionGate scopedReplyFamily list alist option pair

(* A successfully evaluated case contributes at most its own declared label.
   Different labels can still point at the same missing ground. *)
Triviality soo_one:
  sf_one eval c = SOME piece ==> piece = [] \/ ?g. piece = [(sf_id c,g)]
Proof
  Cases_on `c` >> simp[sf_one_def,sf_id_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  rw[] >> Cases_on `b = 0` >> gvs[OPTION_BIND_SOME,OPTION_MAP_EQ_SOME]
QED

Theorem soo_require_ids:
  !cs slots. ALL_DISTINCT (MAP sf_id cs) /\ sf_require_with eval cs = SOME slots ==>
    ALL_DISTINCT (MAP FST slots) /\ !id. MEM id (MAP FST slots) ==> MEM id (MAP sf_id cs)
Proof
  Induct >> simp[sf_require_with_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> imp_res_tac soo_one >> gvs[] >> metis_tac[]
QED

Triviality soo_fields:
  LENGTH q = 7 /\ row = q ++ [answer] ==>
  LENGTH row = 8 /\ EL 6 row = EL 6 q /\ EL 7 row = answer /\ row = q ++ [EL 7 row]
Proof strip_tac >> simp[EL_APPEND_EQN]
QED

(* The observation carries the invocation's argument and reply together with
   its own journal. Its missing list is the ordered deduplication of the
   unfunded active grounds; the labelled slots retain their multiplicity. *)
Theorem soo_wait:
  sf_gate fs edition q row journal = SFWait slots missing ==>
  ALL_DISTINCT (MAP FST slots) /\ missing = sf_holes fs slots /\ missing <> [] /\
  LENGTH q = 7 /\ LENGTH row = 8 /\ EVERY (λr. LENGTH r = 8) journal /\
  EL 6 row = EL 6 q /\ EL 7 row = LAST row /\ row = q ++ [EL 7 row]
Proof
  Cases_on `edition` >> simp[sf_gate_def] >> BasicProvers.every_case_tac >>
  strip_tac >> gvs[sf_wf_def,sf_require_def,EVERY_MEM,combinTheory.o_DEF] >> metis_tac[soo_fields,soo_require_ids]
QED

Theorem soo_request_exact:
  sf_gate fs edition q row journal = SFWait slots missing ==>
  (sig_select edition (SFWait slots missing) catalog (SIGRequest id) = SOME (SIGAsk id g) <=>
   MEM (id,g) slots /\ MEM g missing)
Proof
  strip_tac >> drule soo_wait >> simp[sig_select_ask] >>
  metis_tac[ALOOKUP_MEM,ALOOKUP_ALL_DISTINCT_MEM]
QED
