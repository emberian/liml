Theory scopedControlMenu
Ancestors scopedInteractionGate scopedInteractionWords scopedObserverOffer scopedReplyFamily
          arithmetic list alist option pair sorting

(* Assign ordinals before removing funded sites. Edition names are in the
   receiver's catalog order, followed by the parked occurrence's Resume. *)
Definition scm_choices_def:
  scm_choices (SFWait slots missing) catalog =
    MAP (λs. SIGRequest (FST s)) slots ++ MAP (λd. SIGAdopt (FST d)) catalog ++ [SIGResume] /\
  scm_choices SFUnavailable catalog = [] /\
  scm_choices (SFPaid slots) catalog = []
End

(* The resident ranks Resume only when the current residual is empty. The
   underlying port still allows the owner to retry any parked wait. *)
Definition scm_enabled_def:
  scm_enabled (SFWait slots missing) SIGResume = (missing = []) /\
  scm_enabled _ _ = T
End

Definition scm_menu_def:
  scm_menu ed seen catalog =
    let choices = scm_choices seen catalog;
        at = λi. EL i choices;
        select = sig_select ed seen catalog in
    MAP (λi. (i,at i,THE (select (at i))))
        (FILTER (λi. scm_enabled seen (at i) /\ IS_SOME (select (at i)))
                (GENLIST I (LENGTH choices)))
End

Theorem scm_menu_member:
  MEM (i,ch,e) (scm_menu ed seen cat) <=>
  i < LENGTH (scm_choices seen cat) /\ EL i (scm_choices seen cat) = ch /\
  sig_select ed seen cat ch = SOME e /\ scm_enabled seen ch
Proof
  simp[scm_menu_def,LET_THM,MEM_MAP,MEM_FILTER,MEM_GENLIST] >>
  Cases_on `sig_select ed seen cat ch` >> rw[] >> gvs[] >> metis_tac[option_CLAUSES]
QED

Theorem scm_menu_ordinals:
  ALL_DISTINCT (MAP FST (scm_menu ed seen cat))
Proof
  simp[scm_menu_def,LET_THM,MAP_MAP_o,combinTheory.o_DEF] >>
  irule FILTER_ALL_DISTINCT >> simp[ALL_DISTINCT_GENLIST]
QED

(* Python's stable priority sort uses the order of these original ordinals
   on ties, including after it skips a funded request. *)
Theorem scm_menu_order:
  SORTED $< (MAP FST (scm_menu ed seen cat))
Proof
  simp[scm_menu_def,LET_THM,MAP_MAP_o,combinTheory.o_DEF] >>
  irule SORTED_FILTER >> simp[transitive_LESS,SORTED_EL_LESS,EL_GENLIST]
QED

Triviality scm_choice_complete:
  sig_select ed seen cat ch = SOME e ==> MEM ch (scm_choices seen cat)
Proof
  Cases_on `seen` >> Cases_on `ch` >>
  simp[scm_choices_def,sig_select_def,OPTION_BIND_SOME,AllCaseEqs(),MEM_MAP] >>
  rw[] >> imp_res_tac ALOOKUP_MEM >> metis_tac[FST]
QED

Theorem scm_select_exact:
  (?i. MEM (i,ch,e) (scm_menu ed seen cat)) <=>
  sig_select ed seen cat ch = SOME e /\ scm_enabled seen ch
Proof simp[scm_menu_member] >> metis_tac[MEM_EL,scm_choice_complete]
QED

Triviality scm_choice_at:
  i < LENGTH (scm_choices (SFWait slots missing) cat) ==>
  EL i (scm_choices (SFWait slots missing) cat) =
  if i < LENGTH slots then SIGRequest (FST (EL i slots))
  else if i < LENGTH slots + LENGTH cat then SIGAdopt (FST (EL (i-LENGTH slots) cat))
  else SIGResume
Proof
  simp[scm_choices_def,EL_APPEND_EQN] >> rw[] >> gvs[EL_MAP] >>
  `i - (LENGTH cat + LENGTH slots) = 0` by decide_tac >> simp[]
QED

Theorem scm_request:
  ALL_DISTINCT (MAP FST slots) ==>
  (MEM (i,SIGRequest id,SIGAsk id g) (scm_menu ed (SFWait slots missing) cat) <=>
   i < LENGTH slots /\ EL i slots = (id,g) /\ MEM g missing)
Proof
  strip_tac >> simp[scm_menu_member,sig_select_ask,scm_enabled_def] >>
  Cases_on `i < LENGTH slots`
  >- (`i < LENGTH (scm_choices (SFWait slots missing) cat)` by simp[scm_choices_def] >>
      drule scm_choice_at >> simp[] >> strip_tac >> imp_res_tac ALOOKUP_ALL_DISTINCT_EL >>
      Cases_on `EL i slots` >> gvs[] >> metis_tac[option_CLAUSES]) >>
  Cases_on `i < LENGTH (scm_choices (SFWait slots missing) cat)` >> simp[] >>
  drule scm_choice_at >> Cases_on `i < LENGTH slots + LENGTH cat` >> simp[]
QED

Theorem scm_adopt:
  ALL_DISTINCT (MAP FST cat) ==>
  (MEM (i,SIGAdopt name,SIGGrow name target) (scm_menu ed (SFWait slots missing) cat) <=>
   ?j. j < LENGTH cat /\ i = LENGTH slots + j /\ EL j cat = (name,target) /\ sf_extends ed target)
Proof
  strip_tac >> simp[scm_menu_member,sig_select_adopt,scm_enabled_def] >>
  eq_tac >> strip_tac
  >- (drule scm_choice_at >> rw[] >> gvs[] >>
      qexists_tac `i-LENGTH slots` >> simp[] >>
      `i-LENGTH slots < LENGTH cat` by decide_tac >>
      metis_tac[ALOOKUP_ALL_DISTINCT_EL,PAIR,option_CLAUSES,FST,SND,
                DECIDE ``a <= b ==> b = a + (b-a)``]) >>
  gvs[] >> `LENGTH slots + j < LENGTH (scm_choices (SFWait slots missing) cat)`
    by simp[scm_choices_def] >>
  drule scm_choice_at >> simp[] >> metis_tac[ALOOKUP_ALL_DISTINCT_EL,FST,SND]
QED

Theorem scm_resume:
  MEM (i,SIGResume,SIGStep) (scm_menu ed (SFWait slots missing) cat) <=>
  i = LENGTH slots + LENGTH cat /\ missing = []
Proof
  simp[scm_menu_member,sig_select_resume,scm_enabled_def] >>
  eq_tac >> strip_tac
  >- (drule scm_choice_at >> rw[] >> gvs[scm_choices_def] >> decide_tac) >>
  gvs[] >> simp[scm_choices_def,EL_APPEND_EQN]
QED

(* Emitting a chosen command always uses the original edit envelope. Its
   owner may independently withhold permission even for a locally selected
   entry whose rank, edition and offered facts are all current. *)
Theorem scm_dispatch_exact:
  MEM (i,ch,e) (scm_menu ed seen cat) ==>
  (sig_reserve bound incoming grant prior cursor published
      (SIGOffer branch payload ed seen cat) fresh fs ed q row journal allow ch = SOME e <=>
   bound = SOME incoming /\ grant /\ (case prior of NONE => T | SOME last => last < cursor) /\
   published = SIGOffer branch payload ed seen cat /\ fresh = SOME published /\
   sig_live (sf_gate fs ed q row journal) e /\ allow ch e)
Proof simp[scm_menu_member,sig_reserve_exact] >> metis_tac[]
QED

Theorem scm_word_effect:
  parse pin = SOME (SIGOffer branch payload ed seen cat) /\ MEM (i,ch,e) (scm_menu ed seen cat) ==>
  siw_deliver parse (SIGOffer branch payload ed seen cat)
    (λoffer edit. case offer of SIGOffer b p family verdict catalog =>
                               sig_select family verdict catalog edit) (siw_put pin ch) = SOME e
Proof simp[siw_deliver_def,scm_menu_member]
QED
