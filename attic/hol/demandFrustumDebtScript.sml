Theory demandFrustumDebt
Ancestors demandFrustum generativeDemandTransfer generativeDemandCutEquivalence
          generativeDemandEquivalence generativeDemandGrantSupport generativeDemandProgress
          generativeDemandWire generativeDemandCut generativeDemand generativeFrameWire
          dependentFrameDemand list pair pred_set

(* The unrestricted transcript pays every reached read itself. Bad syntax
   or a bad event may refuse the program, but only a missing grant revokes it. *)
Triviality dfd_issue_not_revoked:
  gd_issue c env tree <> GDRevoked
Proof Cases_on `tree` >> simp[gd_issue_def] >> rpt CASE_TAC >> simp[]
QED
Triviality dfd_route_not_revoked:
  gd_route c parent env tree <> GDRevoked
Proof Cases_on `tree` >> simp[gd_route_def] >> rpt CASE_TAC >> simp[dfd_issue_not_revoked]
QED
Triviality dfd_start_not_revoked:
  gd_start rows home tree <> GDRevoked
Proof simp[gd_start_def] >> rpt CASE_TAC >> simp[dfd_issue_not_revoked]
QED
Triviality dfd_paid_step:
  gd_step (gd_required s e) s e = GDRevoked <=> s = GDRevoked
Proof
  Cases_on `s` >> PairCases_on `e` >>
  rw[gd_required_def,gd_step_def,dfd_route_not_revoked] >> gvs[]
QED
Triviality dfd_paid_transcript:
  !es s. FST (gd_transcript s es) = GDRevoked <=> s = GDRevoked
Proof Induct >> simp[gd_transcript_def,dfd_paid_step]
QED

Theorem dfd_missing_revoked:
  gdw_run fs im = GDRevoked <=> gdt_missing fs im <> []
Proof
  PairCases_on `im` >> simp[gdw_run_def,gdt_missing_def] >>
  CASE_TAC >> simp[gd_replay_transcript,gd_quote_empty] >>
  rw[] >> fs[dfd_paid_transcript,dfd_start_not_revoked,EVERY_MEM]
QED

Theorem dfd_restore:
  gdw_run old im <> GDRevoked ==>
  gdw_run fs im = if gdt_missing fs im = [] then gdw_run old im else GDRevoked
Proof
  PairCases_on `im` >> simp[gdw_run_def,gdt_missing_def] >>
  CASE_TAC >> simp[gd_cut_recheck]
QED

(* The five-word status (or the singleton refusal) already determines the
   least additional grant set: its upward closure is exactly the set of
   payments for which the receiver does not return the revoked status. *)
Theorem dfd_payment_test:
  gdv_visible (extra ++ fs) im [] <> gd_observe GDRevoked <=>
  set (gdt_missing fs im) SUBSET set extra
Proof simp[gdv_visible_def,gd_replay_def,gde_header_revoked,dfd_missing_revoked,gdt_extra_exact]
QED

Theorem dfd_distinguishing_payment:
  ~(set (gdt_missing fs l) SUBSET set (gdt_missing fs r)) ==>
  gdv_visible (gdt_missing fs r ++ fs) l [] = gd_observe GDRevoked /\
  gdv_visible (gdt_missing fs r ++ fs) r [] <> gd_observe GDRevoked
Proof metis_tac[dfd_payment_test,SUBSET_REFL]
QED

Theorem dfd_same_missing:
  gdv_same NONE l r ==> set (gdt_missing fs l) = set (gdt_missing fs r)
Proof
  simp[gdv_exact,gdv_allowed_def] >> strip_tac >>
  irule SUBSET_ANTISYM >> metis_tac[dfd_distinguishing_payment]
QED

Theorem dfd_guard_same:
  gdv_same mode l r ==> gdv_same mode (gdv_guard l suffix) (gdv_guard r suffix)
Proof
  simp[gdv_exact,gdv_visible_def,gdv_replay_suffix,GSYM gd_replay_append]
QED

Theorem dfd_guard_missing:
  gdv_same NONE l r ==>
  set (gdt_missing fs (gdv_guard l suffix)) = set (gdt_missing fs (gdv_guard r suffix))
Proof metis_tac[dfd_guard_same,dfd_same_missing]
QED

(* A completed archive is also a native debt quote. The output lists may
   present their rows in different orders. *)
Theorem dfd_quote_active:
  gd_active (gdw_run old im) ==>
  gdw_wire (6::(gfw_put_rows fs ++ gdw_put_image im)) =
    9::gfw_put_rows (gdt_missing fs im)
Proof
  PairCases_on `im` >> simp[gdw_quote_words,gdw_run_def,gdw_debts_def,gdt_missing_def] >>
  CASE_TAC >> simp[gd_active_def,gd_quote_def,gd_replay_transcript] >>
  IF_CASES_TAC >> simp[gd_active_def] >>
  CASE_TAC >> simp[]
QED

Theorem dfd_opcode6:
  gdv_same NONE l r /\ gdv_valid l /\ gdv_valid r ==>
  ?ls rs.
    gdw_wire (6::(gfw_put_rows fs ++ gdw_put_image l)) = 9::gfw_put_rows ls /\
    gdw_wire (6::(gfw_put_rows fs ++ gdw_put_image r)) = 9::gfw_put_rows rs /\
    ALL_DISTINCT ls /\ ALL_DISTINCT rs /\ set ls = set rs
Proof
  rw[gdv_valid_def] >>
  qexistsl_tac [`gdt_missing fs l`,`gdt_missing fs r`] >>
  metis_tac[dfd_quote_active,gdt_missing_distinct,dfd_same_missing]
QED

Triviality dfd_missing_member:
  MEM f (gdt_missing fs im) <=>
    ~MEM f fs /\ MEM f (gdt_missing [] im)
Proof PairCases_on `im` >> simp[gdt_missing_def] >> CASE_TAC >> simp[gd_quote_member] >> metis_tac[]
QED

Triviality dfd_missing_supported:
  MEM f (gdt_missing fs im) ==> MEM f gd_complete_grants
Proof
  PairCases_on `im` >> simp[gdt_missing_def] >> CASE_TAC >> simp[gd_quote_member] >>
  mp_tac (Q.SPECL [`im2`,`gd_start im1 im0 x`] gd_transcript_supported) >>
  simp[gd_start_supported,EVERY_MEM]
QED

(* One experiment isolates one grant: reopen with every physical grant but
   that one and submit no events. Revocation identifies a reached read. *)
Theorem dfd_single_probe:
  gdv_visible (FILTER (λu. u <> f) gd_complete_grants) im [] = gd_observe GDRevoked <=>
  MEM f (gdt_missing [] im)
Proof
  simp[gdv_visible_def,gd_replay_def,gde_header_revoked,dfd_missing_revoked] >>
  PairCases_on `im` >> simp[gdt_missing_def] >> CASE_TAC >>
  simp[gd_quote_empty,gd_quote_member,EVERY_MEM,MEM_FILTER] >>
  mp_tac (Q.SPECL [`im2`,`gd_start im1 im0 x`] gd_transcript_supported) >>
  simp[gd_start_supported,EVERY_MEM] >> metis_tac[]
QED

Definition dfd_recover_def:
  dfd_recover fs im =
    FILTER (λf. ~MEM f fs /\
       gdv_visible (FILTER (λu. u <> f) gd_complete_grants) im [] = gd_observe GDRevoked)
      gd_complete_grants
End

Theorem dfd_recover_exact:
  set (dfd_recover fs im) = set (gdt_missing fs im)
Proof
  simp[EXTENSION,dfd_recover_def,MEM_FILTER,dfd_single_probe] >>
  metis_tac[dfd_missing_member,dfd_missing_supported]
QED

Theorem dfd_recover_canonical:
  gdv_same NONE l r ==> dfd_recover fs l = dfd_recover fs r
Proof
  simp[gdv_exact,gdv_allowed_def,dfd_recover_def] >> strip_tac >>
  simp[]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "demandFrustumDebt");
