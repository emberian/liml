Theory residentConvertedReduction
Ancestors
  residentCalculus residentReduction residentConversion residentChecker
  residentConvertedTyping residentConvertedSubstitution relation option list

(* Eliminating a seal can change the representative inferred for a proof.
   A consumer checking against a well-formed dependent type may continue
   to check against precisely the same type before and after the step. *)
Theorem cv_natural_accepted[local]:
  cv_accept J G t RNat <=> cv_synth J G t RNat
Proof
  simp[cv_accept_def,cv_type_nat]
QED

Theorem cv_add_accepted[local]:
  cv_accept J G (RAdd a b) A <=>
    A = RNat /\ cv_accept J G a RNat /\ cv_accept J G b RNat
Proof
  Cases_on `A` >> simp[cv_accept_def,cv_synth_shape,cv_type_nat,cv_type_equal_def]
QED

Theorem cv_step_preserves_type:
  !t u. rc_step t u ==> !J G A. cv_accept J G t A ==> cv_accept J G u A
Proof
  ho_match_mp_tac rc_step_ind >> rpt conj_tac
  >- metis_tac[cv_let_beta_preservation]
  >- (simp[cv_accept_def,cv_synth_shape] >> metis_tac[cv_type_trans])
  >- simp[cv_add_accepted,cv_natural_accepted,cv_synth_shape]
  >- (rpt gen_tac >> strip_tac >> simp[cv_add_accepted] >> metis_tac[])
  >> rpt gen_tac >> strip_tac >> simp[cv_add_accepted] >> metis_tac[]
QED

Theorem cv_checked_steps:
  !t u. RTC rc_step t u ==>
    !J G A. cv_accept J G t A ==> cv_accept J G u A
Proof
  ho_match_mp_tac RTC_INDUCT >> metis_tac[cv_step_preserves_type]
QED

Theorem cv_decide_preserved:
  RTC rc_step t u /\ cv_decide facts G t A ==> cv_decide facts G u A
Proof
  rw[cv_decide_exact] >> metis_tac[cv_checked_steps]
QED

Theorem cv_progress_natural[local]:
  !t. cv_synth J [] t RNat ==> (?n. t = RLit n) \/ ?u. rc_step t u
Proof
  Induct >> simp[cv_synth_shape,rc_lookup_def] >> metis_tac[rc_step_rules]
QED

Theorem cv_closed_progress:
  cv_accept J [] t A ==>
    (?u. rc_step t u) \/
    (?n. t = RLit n /\ A = RNat) \/
    (?r q k. t = RKnown r q k /\ J r q k /\
             cv_type_equal (RGround (RLit r) (RLit q)) A)
Proof
  Cases_on `t` >> simp[cv_accept_def,cv_synth_shape,rc_lookup_def] >>
  metis_tac[cv_progress_natural,cv_type_nat,cv_type_sym,rc_step_rules]
QED

Theorem cv_normalize_canonical:
  cv_accept J [] t A ==>
    cv_accept J [] (rc_normalize t) A /\
    ((?n. rc_normalize t = RLit n /\ A = RNat) \/
     (?r q k. rc_normalize t = RKnown r q k /\ J r q k /\
              cv_type_equal (RGround (RLit r) (RLit q)) A))
Proof
  metis_tac[cv_closed_progress,rc_normalize_total,rc_next_exact,
            cv_checked_steps,optionTheory.NOT_NONE_SOME]
QED

(* The exact head constructor is observable: two facts that happen to
   return the same ticket cannot stand in for one another. The residual
   proof names a fact from the same admitted database and the same
   root/query, including when the original annotation used computed indices. *)
Theorem cv_grounded_normalization:
  cv_decide facts [] t (RGround r q) ==>
    ?root query ticket.
       rc_normalize t = RKnown root query ticket /\
       MEM (root,query,ticket) facts /\
       !e. rc_eval e r = root /\ rc_eval e q = query /\ rc_eval e t = ticket
Proof
  simp[cv_decide_exact] >> strip_tac >>
  drule cv_normalize_canonical >>
  simp[cv_type_equal_def,cv_index_equal_exact,rc_admits_def] >>
  metis_tac[rc_normalize_eval,rc_eval_def]
QED

Theorem cv_natural_normalization:
  cv_decide facts [] t RNat ==>
    !e. rc_normalize t = RLit (rc_eval e t)
Proof
  simp[cv_decide_exact] >> strip_tac >>
  drule cv_normalize_canonical >> simp[cv_type_equal_def] >>
  metis_tac[rc_normalize_eval,rc_eval_def]
QED

(* Rechecking a residual at a new cut has exactly two obligations. The
   destination must admit the surviving receipt and must form the indices
   in the requested type. Unused premises can disappear during reduction. *)
Theorem cv_normal_form_recheck:
  cv_decide old [] t (RGround r q) ==>
    ?root query ticket.
      rc_normalize t = RKnown root query ticket /\
      MEM (root,query,ticket) old /\
      !fresh. cv_decide fresh [] (rc_normalize t) (RGround r q) <=>
              cv_wft (rc_admits fresh) [] (RGround r q) /\
              MEM (root,query,ticket) fresh
Proof
  strip_tac >> drule cv_grounded_normalization >> strip_tac >>
  qexistsl_tac [`root`,`query`,`ticket`] >>
  simp[cv_decide_exact,cv_accept_def,cv_synth_shape,cv_wfctx_def,
       rc_admits_def,cv_type_equal_def,cv_index_equal_exact,rc_eval_def] >>
  metis_tac[]
QED

Theorem cv_rechecking_erased_dependencies:
  let old = [(5,9,66);(7,23,91)] in
  let fresh = [(7,23,91)] in
  let receipt = RKnown 7 23 91 in
  let dropped = RKnown 5 9 66 in
  let t = RLet dropped receipt in
  let A = RGround (RLit 7) (RLit 23) in
  let B = RGround (RLet dropped (RLit 7)) (RLit 23) in
    cv_decide old [] t A /\ ~cv_decide fresh [] t A /\
    rc_normalize t = receipt /\ cv_decide fresh [] (rc_normalize t) A /\
    cv_type_equal A B /\ cv_decide old [] receipt B /\
    ~cv_decide fresh [] receipt B
Proof EVAL_TAC
QED

(* A seal whose declared query is computed steps to a receipt whose query
   is literal. Those principal types differ as syntax. Acceptance against
   the declared type survives the step. *)
Theorem cv_seal_changes_principal:
  let J = rc_admits [(7,23,91)] in
  let root = RAdd (RLit 3) (RLit 4) in
  let query = RAdd (RLit 20) (RLit 3) in
  let t = RSeal root query (RKnown 7 23 91) in
  let A = RGround root query in
    rc_next t = SOME (RKnown 7 23 91) /\
    cv_infer J [] t = SOME A /\
    cv_infer J [] (RKnown 7 23 91) <> SOME A /\
    cv_decide [(7,23,91)] [] (RKnown 7 23 91) A
Proof EVAL_TAC
QED

(* A quotation may capture a telescope whose types refer to admitted facts.
   Keeping the telescope and declaration fixed gives a precise cut-change
   test for open programs, including computed annotations. *)
Definition cv_supported_type_def[simp]:
  cv_supported_type J RNat = T /\
  cv_supported_type J (RGround r q) = (rc_supported J r /\ rc_supported J q)
End

Theorem cv_synth_required[local]:
  !G t A. cv_synth J G t A ==> rc_supported J t
Proof
  ho_match_mp_tac cv_synth_ind >> simp[rc_supported_def,MEM_APPEND] >> metis_tac[]
QED

Theorem cv_synth_retag[local]:
  !G t A. cv_synth J G t A ==>
    !store. rc_supported store t ==> cv_synth store G t A
Proof
  ho_match_mp_tac cv_synth_ind >> simp[rc_supported_def,MEM_APPEND] >>
  rpt strip_tac >> metis_tac[cv_synth_rules]
QED

Theorem cv_synth_recheck:
  cv_synth J G t A ==> (cv_synth H G t A <=> rc_supported H t)
Proof metis_tac[cv_synth_required,cv_synth_retag]
QED

Theorem cv_accept_recheck:
  cv_accept J G t A ==> (cv_accept H G t A <=> rc_supported H t)
Proof rw[cv_accept_def] >> metis_tac[cv_synth_required,cv_synth_retag]
QED

Theorem cv_type_recheck:
  cv_wft J G A ==> (cv_wft H G A <=> cv_supported_type H A)
Proof
  Cases_on `A` >> simp[cv_wft_def,cv_infer_exact] >> metis_tac[cv_synth_recheck]
QED

Theorem cv_telescope_recheck:
  !G. cv_wfctx J G ==>
    (cv_wfctx H G <=> EVERY (cv_supported_type H) G)
Proof
  Induct >> simp[cv_wfctx_def] >> metis_tac[cv_type_recheck]
QED

Theorem cv_cut_recheck:
  cv_decide old G t A ==>
    (cv_decide fresh G t A <=>
       EVERY (cv_supported_type (rc_admits fresh)) G /\
       cv_supported_type (rc_admits fresh) A /\
       rc_supported (rc_admits fresh) t)
Proof
  simp[cv_decide_exact] >>
  metis_tac[cv_telescope_recheck,cv_type_recheck,cv_accept_recheck]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentConvertedReduction");
