Theory scopedInteractionGate
Ancestors scopedDebtAdmission scopedFamilyGrowth scopedReplyFamily interactionNet
          list alist pair option arithmetic

Datatype:
  sig_choice = SIGRequest num | SIGAdopt num | SIGResume
End
Datatype:
  sig_effect = SIGAsk num (num # num # num) | SIGGrow num sf_edition | SIGStep
End

(* The remaining payload is compared in full. The host instantiates it with
   the ticket and the remaining canonical public fields of the parked offer. *)
Datatype:
  sig_offer = SIGOffer (num # num) 'a sf_edition sf_verdict ((num # sf_edition) list)
End

(* An edit carries just a site or an edition name. Resolve the corresponding
   ground or complete family from the receiver's own finite tables. *)
Definition sig_select_def:
  sig_select ed (SFWait slots missing) catalog (SIGRequest id) =
    OPTION_BIND (ALOOKUP slots id) (λg. if MEM g missing then SOME (SIGAsk id g) else NONE) /\
  sig_select ed (SFWait slots missing) catalog (SIGAdopt name) =
    OPTION_BIND (ALOOKUP catalog name)
      (λnewed. if sf_extends ed newed then SOME (SIGGrow name newed) else NONE) /\
  sig_select ed (SFWait slots missing) catalog SIGResume = SOME SIGStep /\
  sig_select ed SFUnavailable catalog choice = NONE /\
  sig_select ed (SFPaid slots) catalog choice = NONE
End

(* Deposits can precede the next resident step. An earlier displayed wait
   is insufficient to reserve a lookup for an already supplied triple. *)
Definition sig_live_def:
  sig_live (SFWait slots missing) (SIGAsk id g) =
    (ALOOKUP slots id = SOME g /\ MEM g missing) /\
  sig_live SFUnavailable (SIGAsk id g) = F /\
  sig_live (SFPaid slots) (SIGAsk id g) = F /\
  sig_live result (SIGGrow name ed) = T /\
  sig_live result SIGStep = T
End

Definition sig_reserve_with_def:
  sig_reserve_with passed published presented fresh ed verdict allow choice =
    if passed /\ published = presented /\ fresh = SOME presented then
      case presented of SIGOffer branch payload offered seen catalog =>
        if offered = ed then
          OPTION_BIND (sig_select ed seen catalog choice)
            (λaction. if sig_live verdict action /\ allow choice action
                      then SOME action else NONE)
        else NONE
    else NONE
End

Definition sig_reserve_def:
  sig_reserve bound incoming grant prior cursor published presented fresh fs ed q row j allow choice =
    sig_reserve_with (iplan bound incoming grant prior cursor T = 2) published presented fresh ed
                     (sf_gate fs ed q row j) allow choice
End

Theorem sig_reserve_exact:
  sig_reserve bound incoming grant prior cursor published
      (SIGOffer branch payload offered seen catalog) fresh fs ed q row j allow choice = SOME action <=>
  bound = SOME incoming /\ grant /\ (case prior of NONE => T | SOME last => last < cursor) /\
  published = SIGOffer branch payload offered seen catalog /\ fresh = SOME published /\ offered = ed /\
  sig_select ed seen catalog choice = SOME action /\
  sig_live (sf_gate fs ed q row j) action /\ allow choice action
Proof
  simp[sig_reserve_def,sig_reserve_with_def,iplan_def,OPTION_BIND_SOME,COND_RAND,COND_RATOR] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem sig_select_ask:
  sig_select ed seen catalog (SIGRequest id) = SOME action <=>
  ?slots missing g. seen = SFWait slots missing /\ ALOOKUP slots id = SOME g /\
                    MEM g missing /\ action = SIGAsk id g
Proof Cases_on `seen` >> simp[sig_select_def,OPTION_BIND_SOME,COND_RAND,COND_RATOR] >> metis_tac[]
QED

Theorem sig_select_adopt:
  sig_select ed seen catalog (SIGAdopt name) = SOME action <=>
  ?slots missing newed. seen = SFWait slots missing /\ ALOOKUP catalog name = SOME newed /\
                         sf_extends ed newed /\ action = SIGGrow name newed
Proof Cases_on `seen` >> simp[sig_select_def,OPTION_BIND_SOME,COND_RAND,COND_RATOR] >> metis_tac[]
QED

Theorem sig_select_resume:
  sig_select ed seen catalog SIGResume = SOME action <=>
  (?slots missing. seen = SFWait slots missing) /\ action = SIGStep
Proof Cases_on `seen` >> simp[sig_select_def]
QED

Theorem sig_ask_exact:
  sig_reserve bound incoming grant prior cursor published
      (SIGOffer branch payload offered (SFWait slots missing) catalog) fresh fs ed q row j allow (SIGRequest id) =
      SOME (SIGAsk id g) <=>
  bound = SOME incoming /\ grant /\ (case prior of NONE => T | SOME last => last < cursor) /\
  published = SIGOffer branch payload offered (SFWait slots missing) catalog /\
  fresh = SOME published /\ offered = ed /\ ALOOKUP slots id = SOME g /\ MEM g missing /\
  allow (SIGRequest id) (SIGAsk id g) /\
  ?current debt. sf_gate fs ed q row j = SFWait current debt /\ ALOOKUP current id = SOME g /\ MEM g debt
Proof
  Cases_on `sf_gate fs ed q row j` >>
  simp[sig_reserve_exact,sig_select_ask,sig_live_def] >> metis_tac[]
QED

Theorem sig_adopt_exact:
  sig_reserve bound incoming grant prior cursor published
      (SIGOffer branch payload offered (SFWait slots missing) catalog) fresh fs ed q row j allow (SIGAdopt name) =
      SOME (SIGGrow name newed) <=>
  bound = SOME incoming /\ grant /\ (case prior of NONE => T | SOME last => last < cursor) /\
  published = SIGOffer branch payload offered (SFWait slots missing) catalog /\
  fresh = SOME published /\ offered = ed /\ ALOOKUP catalog name = SOME newed /\
  sf_extends ed newed /\ allow (SIGAdopt name) (SIGGrow name newed)
Proof simp[sig_reserve_exact,sig_select_adopt,sig_live_def,CONJ_ASSOC]
QED

(* No handler is dispatched by an unreserved command. A reserved request
   names a lookup obligation; the donor may still decline to supply it. *)
Definition sig_dispatch_def:
  sig_dispatch lookup grow advance NONE = NONE /\
  sig_dispatch lookup grow advance (SOME (SIGAsk id g)) = lookup id g /\
  sig_dispatch lookup grow advance (SOME (SIGGrow name ed)) = grow name ed /\
  sig_dispatch lookup grow advance (SOME SIGStep) = advance
End

Theorem sig_stale_inert:
  bound <> SOME incoming \/ ~grant \/ (?last. prior = SOME last /\ cursor <= last) \/
  published <> presented \/ fresh <> SOME presented ==>
    sig_dispatch lookup grow advance
      (sig_reserve bound incoming grant prior cursor published presented fresh fs ed q row j allow choice) = NONE
Proof
  Cases_on `presented` >> rename1 `SIGOffer br obj ed0 seen cat` >>
  Cases_on `sig_reserve bound incoming grant prior cursor published
              (SIGOffer br obj ed0 seen cat) fresh fs ed q row j allow choice` >>
  simp[sig_dispatch_def] >> fs[sig_reserve_exact] >> Cases_on `prior` >> gvs[] >> decide_tac
QED

Theorem sig_current_debt:
  sig_reserve bound incoming grant prior cursor published presented fresh fs ed q row j allow (SIGRequest id) =
    SOME (SIGAsk id g) ==>
  ~MEM g fs /\ ?slots missing. sf_gate fs ed q row j = SFWait slots missing /\
    MEM (id,g) slots /\ MEM g missing
Proof
  Cases_on `presented` >> simp[sig_reserve_exact] >> strip_tac >>
  Cases_on `sf_gate fs ed q row j` >> fs[sig_live_def] >>
  imp_res_tac sdp_reached >> fs[sf_holes_mem] >> metis_tac[ALOOKUP_MEM]
QED

Theorem sig_ineligible_inert:
  (!effect. sig_select ed seen catalog choice = SOME effect ==>
            ~sig_live (sf_gate fs ed q row j) effect \/ ~allow choice effect) ==>
  sig_dispatch lookup grow advance
    (sig_reserve bound incoming grant prior cursor published (SIGOffer branch payload ed seen catalog)
                 fresh fs ed q row j allow choice) = NONE
Proof
  Cases_on `sig_reserve bound incoming grant prior cursor published (SIGOffer branch payload ed seen catalog)
                        fresh fs ed q row j allow choice` >>
  simp[sig_dispatch_def] >> fs[sig_reserve_exact] >> metis_tac[]
QED

(* Reopening a parked image retains its historical slots, but the choices
   offered to the editor use the newly assessed positive and missing facts.
   A completely funded occurrence can still be waiting for its Resume. *)
Definition sig_reopen_def:
  sig_reopen branch payload ed (SFWait slots oldDebt) catalog now =
    SOME (SIGOffer branch payload ed (SFWait slots (sf_holes now slots)) catalog) /\
  sig_reopen branch payload ed (SFPaid slots) catalog now = NONE /\
  sig_reopen branch payload ed SFUnavailable catalog now = NONE
End

Theorem sig_historical_wait_reopened:
  sf_gate old ed q row j = SFWait slots oldDebt ==>
  sig_reopen branch payload ed (sf_gate old ed q row j) catalog now =
    SOME (SIGOffer branch payload ed (SFWait slots (sf_holes now slots)) catalog) /\
  sf_gate now ed q row j = sdp_view slots now
Proof simp[sig_reopen_def] >> metis_tac[sdp_reached]
QED

Theorem sig_reopened_request:
  sf_gate old ed q row j = SFWait slots oldDebt ==>
  (sig_select ed (SFWait slots (sf_holes now slots)) catalog (SIGRequest id) = SOME (SIGAsk id g) <=>
   ALOOKUP slots id = SOME g /\ ~MEM g now)
Proof
  simp[sig_select_ask,sf_holes_mem,MEM_MAP] >>
  metis_tac[ALOOKUP_MEM,SND]
QED

Theorem sig_paid_before_resume:
  sf_gate old ed q row j = SFWait slots oldDebt /\ sf_holes now slots = [] ==>
  sf_gate now ed q row j = SFPaid slots /\
  sig_select ed (SFWait slots (sf_holes now slots)) catalog SIGResume = SOME SIGStep /\
  !id. sig_select ed (SFWait slots (sf_holes now slots)) catalog (SIGRequest id) = NONE
Proof
  strip_tac >> imp_res_tac sdp_reached >>
  simp[sdp_view_def,sig_select_def] >> Cases_on `ALOOKUP slots id` >> simp[]
QED
