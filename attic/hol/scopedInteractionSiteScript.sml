Theory scopedInteractionSite
Ancestors scopedInteractionGate scopedFamilyGrowth scopedReplyFamily scopedOperationProgram
          interactionNet list alist option pair

(* The first site asks about the argument; the second asks about the
   returned value. A real turn whose reply equals its argument identifies
   their evidence triples while preserving both site names. *)
Definition sis_edition_def:
  sis_edition = SFEdition SONat 1
    [SFCase 1 (SFBool T) (SFLit 8) (SFLit 4) SFArg;
     SFCase 2 (SFBool T) (SFLit 8) (SFLit 4) SFResult]
End

Definition sis_observe_def:
  sis_observe cut n reply =
    let q = [0;0;0;0;0;0;n] in sf_gate cut sis_edition q (q ++ [reply]) []
End

Theorem sis_shared_return:
  sis_observe [] n n = SFWait [(1,8,4,n);(2,8,4,n)] [(8,4,n)] /\
  sis_observe [(8,4,n)] n n = SFPaid [(1,8,4,n);(2,8,4,n)]
Proof
  mp_tac (Q.INST [`n` |-> `n`] sfg_equal_reply_collapses_debt) >>
  simp[sis_observe_def,sis_edition_def]
QED

Theorem sis_two_sites:
  let select = sig_select sis_edition (sis_observe [] n n) catalog in
    select (SIGRequest 1) = SOME (SIGAsk 1 (8,4,n)) /\
    select (SIGRequest 2) = SOME (SIGAsk 2 (8,4,n))
Proof simp[LET_THM,sis_shared_return,sig_select_def,ALOOKUP_def]
QED

(* Even a decoder given the entire offered verdict together with the
   chosen triple cannot recover which of these two requests was made. *)
Theorem sis_fact_forgets_site:
  ~?recover. !id fact.
    sig_select sis_edition (sis_observe [] n n) catalog (SIGRequest id) =
      SOME (SIGAsk id fact) ==> recover (sis_observe [] n n) fact = id
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `n`, `catalog` |-> `catalog`] sis_two_sites) >>
  simp[LET_THM] >> metis_tac[DECIDE ``1n <> 2``]
QED

(* An issued receipt with a different result can separate the obligations.
   If the owner already has the argument's fact, only the result site
   remains requestable. Paying that second fact closes both menus. *)
Theorem sis_changed_return:
  n <> m ==>
  let selected = sig_select sis_edition (sis_observe [(8,4,n)] n m) catalog;
      funded = sig_select sis_edition (sis_observe [(8,4,m);(8,4,n)] n m) catalog in
    selected (SIGRequest 1) = NONE /\
    selected (SIGRequest 2) = SOME (SIGAsk 2 (8,4,m)) /\
    funded (SIGRequest 1) = NONE /\ funded (SIGRequest 2) = NONE
Proof
  strip_tac >>
  assume_tac (SIMP_RULE (srw_ss()) [LET_THM] sfg_changed_reply_splits_debt) >>
  simp[sis_observe_def,sis_edition_def,LET_THM,sig_select_def,ALOOKUP_def]
QED

(* Both controls reach the same owner, offer and checked cut. Admitting
   just the first site changes what can be requested before funding. *)
Theorem sis_site_scrutiny:
  let q = [0;0;0;0;0;0;n]; seen = sis_observe [] n n;
      offer = SIGOffer branch payload sis_edition seen catalog;
      run = \cut. sig_reserve (SOME route) route T NONE cursor
          offer offer (SOME offer) cut sis_edition q (q ++ [n]) [];
      allow = \choice effect. choice = SIGRequest 1 in
    run [] allow (SIGRequest 1) = SOME (SIGAsk 1 (8,4,n)) /\
    run [] allow (SIGRequest 2) = NONE /\
    run [] (K (K T)) (SIGRequest 2) = SOME (SIGAsk 2 (8,4,n)) /\
    run [(8,4,n)] (K (K T)) (SIGRequest 2) = NONE /\
    ~(?pay. !id g. sig_select sis_edition seen catalog (SIGRequest id) =
        SOME (SIGAsk id g) ==> (pay g <=> allow (SIGRequest id) (SIGAsk id g)))
Proof
  simp[LET_THM,sig_reserve_def,iplan_def,sig_reserve_with_def,
       GSYM (SIMP_RULE (srw_ss()) [LET_THM] sis_observe_def),
       sis_shared_return,sig_select_def,sig_live_def,ALOOKUP_def] >>
  gen_tac >> Cases_on `pay (8,4,n)`
  >- (qexists_tac `2` >> simp[]) >> qexists_tac `1` >> simp[]
QED
