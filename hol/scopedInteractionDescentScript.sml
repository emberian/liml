Theory scopedInteractionDescent
Ancestors scopedInteractionGate alist option list pair sum

(* The domain can be one issued offer's menu, its reachable descendants, or
   a sender/receiver installation's reachable (offer,command,cut) states. *)
Definition sid_descends_def:
  sid_descends live view out <=>
    !x y. live x /\ live y /\ view x = view y ==> out x = out y
End

Theorem sid_factor:
  sid_descends live view out <=> ?f. !x. live x ==> f (view x) = out x
Proof
  eq_tac
  >- (strip_tac >> qexists_tac `λv. out (@x. live x /\ view x = v)` >>
      rw[] >> SELECT_ELIM_TAC >> metis_tac[sid_descends_def])
  >> simp[sid_descends_def] >> metis_tac[]
QED

(* A partial result has two observations. Refusal can be observed even
   by a client that erases every field of an accepted action. *)
Triviality sid_result_eq:
  OPTION_MAP see p = OPTION_MAP see q <=>
   (IS_SOME p <=> IS_SOME q) /\
   (!a b. p = SOME a /\ q = SOME b ==> see a = see b)
Proof Cases_on `p` >> Cases_on `q` >> simp[]
QED

Theorem sid_scrutiny_exact:
  sid_descends live view (λx. OPTION_MAP see (run x)) <=>
  sid_descends live view (λx. IS_SOME (run x)) /\
  (!x y a b. live x /\ live y /\ view x = view y /\
             run x = SOME a /\ run y = SOME b ==> see a = see b)
Proof
  simp[sid_descends_def,sid_result_eq] >> metis_tac[]
QED

Theorem sid_refine_pair:
  sid_descends live detail view /\ sid_descends live detail out <=>
  sid_descends live detail (λx. (view x,out x))
Proof simp[sid_descends_def] >> metis_tac[]
QED

(* A finite public table materializes the unique reachable result and
   returns NONE outside its domain. When run already returns an option,
   SOME NONE is a recorded refusal and NONE is an unpublished choice. *)
Definition sid_lookup_def:
  sid_lookup rows view run v = ALOOKUP (MAP (λx. (view x,run x)) rows) v
End

Theorem sid_lookup_outside:
  sid_lookup rows view run v = NONE <=> ~MEM v (MAP view rows)
Proof
  simp[sid_lookup_def,ALOOKUP_NONE,MAP_MAP_o,combinTheory.o_DEF,ETA_AX]
QED

Theorem sid_lookup_exact:
  sid_descends (λx. MEM x rows) view run <=>
  !x. MEM x rows ==> sid_lookup rows view run (view x) = SOME (run x)
Proof
  eq_tac
  >- (rpt strip_tac >>
      Cases_on `sid_lookup rows view run (view x)`
      >- (fs[sid_lookup_outside,MEM_MAP] >> metis_tac[]) >>
      gvs[sid_lookup_def] >> imp_res_tac ALOOKUP_MEM >>
      fs[MEM_MAP,sid_descends_def] >> metis_tac[])
  >> simp[sid_descends_def] >> metis_tac[SOME_11]
QED

Theorem sid_compose:
  sid_descends live first out /\
  (!x. live x ==> middle (first x) = out x) /\
  sid_descends (λv. ?x. live x /\ first x = v) second middle ==>
  sid_descends live (second o first) out
Proof simp[sid_descends_def,combinTheory.o_DEF] >> metis_tac[]
QED

(* The erasure available to a physical queue retains the triple to obtain,
   the complete edition to adopt, or the resume action. *)
Definition sid_physical_def:
  sid_physical (SIGAsk label ground) = INL ground /\
  sid_physical (SIGGrow alias ed) = INR (SOME ed) /\
  sid_physical SIGStep = INR NONE
End

Definition sid_menu_def:
  sid_menu ed seen catalog pair <=>
    sig_select ed seen catalog (FST pair) = SOME (SND pair)
End

Definition sid_vote_def:
  sid_vote now allow pair <=>
    sig_live now (SND pair) /\ allow (FST pair) (SND pair)
End

Theorem sid_menu_reserve:
  let offer = SIGOffer site subject ed seen catalog in
  sid_menu ed seen catalog x ==>
  sig_reserve_with T offer offer (SOME offer) ed now allow (FST x) =
    if sid_vote now allow x then SOME (SND x) else NONE
Proof simp[sid_menu_def,sid_vote_def,sig_reserve_with_def,LET_THM]
QED

(* On matched live offers the physical effect is already a function of the
   queue key. The remaining exact obligation is constancy of the receiver's
   current vote on that key. Aliases can cover both request IDs and edition
   names. The reserve gate independently enforces occurrence and routing. *)
Triviality sid_voted_eq:
  (x = y) ==> ((if b then SOME x else NONE) = (if c then SOME y else NONE) <=> (b <=> c))
Proof Cases_on `b` >> Cases_on `c` >> simp[]
QED

Theorem sid_observe_known_effect:
  (!x. live x ==> checked x = (if vote x then SOME (key x) else NONE)) ==>
  (sid_descends live key checked <=> sid_descends live key vote)
Proof simp[sid_descends_def] >> metis_tac[sid_voted_eq]
QED

Theorem sid_physical_queue:
  let offer = SIGOffer site subject ed seen catalog;
      menu = sid_menu ed seen catalog; key = sid_physical o SND in
  (sid_descends menu key
     (λx. OPTION_MAP sid_physical
       (sig_reserve_with T offer offer (SOME offer) ed now allow (FST x))) <=>
   sid_descends menu key (sid_vote now allow))
Proof
  PURE_REWRITE_TAC[LET_THM] >> BETA_TAC >> irule sid_observe_known_effect >>
  simp[sid_menu_def,sig_reserve_with_def,sid_vote_def,combinTheory.o_DEF] >>
  rw[] >> gvs[]
QED

(* A queue intended for *any* future voting policy cannot retain a
   nontrivial alias class containing even one presently reservable action.
   The distinguishing policy admits just that reachable occurrence. *)
Triviality sid_votes_pair:
  (!vote. (earned x /\ vote x <=> earned y /\ vote y)) <=>
    ((earned x \/ earned y) ==> x = y)
Proof
  eq_tac
  >- (strip_tac >>
      first_assum (qspec_then `λz. z = x` mp_tac) >>
      first_x_assum (qspec_then `λz. z = y` mp_tac) >>
      simp[] >> metis_tac[]) >>
  strip_tac >> gen_tac >> Cases_on `x = y` >> gvs[] >> metis_tac[]
QED

Theorem sid_all_votes:
  (!vote. sid_descends live view (λx. earned x /\ vote x)) <=>
  (!x y. live x /\ live y /\ view x = view y /\ (earned x \/ earned y) ==> x = y)
Proof simp[sid_descends_def] >> metis_tac[sid_votes_pair]
QED

Theorem sid_queue_all_policies:
  let offer = SIGOffer site subject ed seen catalog;
      menu = sid_menu ed seen catalog; key = sid_physical o SND in
  ((!allow. sid_descends menu key
       (λx. OPTION_MAP sid_physical
         (sig_reserve_with T offer offer (SOME offer) ed now allow (FST x)))) <=>
   (!x y. menu x /\ menu y /\ key x = key y /\
          (sig_live now (SND x) \/ sig_live now (SND y)) ==> x = y))
Proof
  simp[LET_THM,SIMP_RULE (srw_ss()) [LET_THM] sid_physical_queue] >>
  simp[sid_descends_def,sid_vote_def] >> eq_tac >> strip_tac
  >- (rpt gen_tac >>
      first_assum (qspecl_then [`λc e. (c,e) = x`,`x`,`y`] mp_tac) >>
      first_x_assum (qspecl_then [`λc e. (c,e) = y`,`x`,`y`] mp_tac) >>
      simp[PAIR] >> metis_tac[]) >>
  metis_tac[]
QED
