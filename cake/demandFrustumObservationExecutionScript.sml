Theory demandFrustumObservationExecution
Ancestors generativePortGrowthTranslation demandFrustumExecution demandFrustumTranslation
          demandFrustumWire demandFrustumDiagnostic demandFrustumObserver demandFrustumFullAbstraction
          demandFrustumHandoff demandFrustumDebt demandFrustum generativeDemandWire
          generativeFrameWire ml_translator list pred_set
Libs preamble

(* The actual growing-clock dispatcher renders the same open and delivery
   calls that define the observable dialogues. *)
Theorem gdh_native_open:
  AppReturns (LIST_TYPE NUM (4::(gfw_put_rows fs ++ gdw_put_image im))) gpg_service_v
    (LIST_TYPE NUM out) <=> gdh_open fs im = out
Proof simp[gpg_returns_exact,gpg_previous_exact,gdv_old,gdh_open_def]
QED
Theorem gdh_native_delivery:
  AppReturns (LIST_TYPE NUM (5::tag::raw::w::(gfw_put_rows fs ++ offered))) gpg_service_v
    (LIST_TYPE NUM out) <=> gdh_send fs (tag,raw,w) offered = out
Proof simp[gpg_returns_exact,gpg_previous_exact,gdv_old,gdh_send_def]
QED

Theorem gdh_native_observer_complete:
  AppReturns (LIST_TYPE NUM (7::gdv_put_pair (NONE,l,r))) gpg_service_v (LIST_TYPE NUM [10]) <=>
  gdv_valid l /\ gdv_valid r /\
  !n choose old. gdh_observe_with n choose [] (gdh_open old l) =
                 gdh_observe_with n choose [] (gdh_open old r)
Proof simp[gpg_returns_exact,gpg_previous_exact,gdv_dispatch_pair,gdv_yes,gdh_adaptive_full_abstraction]
QED

(* Historical reads have a second public interface, the exact debt quote.
   Equivalent images can differ in the discovery order of distinct facts. *)
Theorem gdh_native_debt_covers:
  AppReturns (LIST_TYPE NUM (7::gdv_put_pair (NONE,l,r))) gpg_service_v (LIST_TYPE NUM [10]) ==>
  ?ls rs. ALL_DISTINCT ls /\ ALL_DISTINCT rs /\ set ls = set rs /\
    AppReturns (LIST_TYPE NUM (6::(gfw_put_rows fs ++ gdw_put_image l))) gpg_service_v
      (LIST_TYPE NUM (9::gfw_put_rows ls)) /\
    AppReturns (LIST_TYPE NUM (6::(gfw_put_rows fs ++ gdw_put_image r))) gpg_service_v
      (LIST_TYPE NUM (9::gfw_put_rows rs))
Proof
  simp[gpg_returns_exact,gpg_previous_exact,gdv_dispatch_pair,gdv_yes,gdv_old] >>
  metis_tac[dfd_opcode6]
QED
