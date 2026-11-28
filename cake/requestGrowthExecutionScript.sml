Theory requestGrowthExecution
Ancestors
  requestMoveExecution requestGrowthCanonical requestGrowth requestGrowthLaws requestGrowthReceipt vatWire vatTranslation ml_translator

Theorem translated_request_growth:
  mode <= 2 ==>
  AppReturns (LIST_TYPE NUM (23::rg_packet mode sel old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM (rg_run mode sel old fresh donors seams fs vs s pre post l r w a B))
Proof simp[worker_returns_exact,wire_request_growth]
QED

Theorem translated_growth_malformed:
  rg_parse ws = NONE ==> AppReturns (LIST_TYPE NUM (23::ws)) vat_wire_v (LIST_TYPE NUM [2])
Proof simp[worker_returns_exact,wire_request_growth_malformed]
QED

(* A reply reported by the translated closure determines a genuine, fully
   framed growth request even if the sender never used our encoder. *)
Theorem translated_growth_observation_exact:
  out <> [2] ==>
  (AppReturns (LIST_TYPE NUM (23::ws)) vat_wire_v (LIST_TYPE NUM out) <=>
   ?m i old fresh donors seams fs vs s pre post l r w a B.
     m <= 2 /\ ws = rg_packet m i old fresh donors seams fs vs s pre post l r w a B /\
     rg_run m i old fresh donors seams fs vs s pre post l r w a B = out)
Proof simp[worker_returns_exact,vat_wire_def,rg_wire_exact]
QED

Theorem translated_growth_ready:
  AppReturns (LIST_TYPE NUM (23::rg_packet 0 i old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM [1]) <=>
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\
  EVERY (\b. rg_body_ok fs vs l B (SND (SND b))) (old ++ donors) /\
  EVERY (rg_agrees (rg_seam_ok fs vs l B) old donors) seams /\ rg_missing fresh donors = []
Proof simp[worker_returns_exact,wire_request_growth,rg_ready_exact]
QED

Theorem translated_growth_only_holes:
  AppReturns (LIST_TYPE NUM (23::rg_packet 0 i old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM (3::holes)) ==>
  !j. MEM j holes <=> MEM j fresh /\ ALOOKUP donors j = NONE
Proof simp[worker_returns_exact,wire_request_growth] >> metis_tac[rg_request_only_holes]
QED

Theorem translated_growth_selected_hole:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\ MEM j (rg_missing fresh donors) ==>
  AppReturns (LIST_TYPE NUM (23::rg_packet 2 j old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM [3;j])
Proof simp[worker_returns_exact,wire_request_growth] >> metis_tac[rg_fresh_hole]
QED

(* Both public operations run the same checked callback at the current cut.
   This equality of all replies includes rejection as well as clock receipts. *)
Theorem translated_growth_old_move:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\ ALOOKUP old i = SOME (route,body) ==>
  (AppReturns (LIST_TYPE NUM (23::rg_packet 1 i old fresh donors seams fs vs s pre post l r w a B))
     vat_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre (post ++ route) l r w a body B))
     vat_wire_v (LIST_TYPE NUM out))
Proof simp[worker_returns_exact,wire_request_growth,wire_request_move] >>
  strip_tac >> drule_all rg_old_preserved >> simp[rg_resume_def]
QED

(* A fresh case can resume while unrelated donors are still outstanding. *)
Theorem translated_growth_fresh_move:
  rg_shape old fresh donors seams /\ rg_keys fs vs l r B /\ MEM j fresh /\
  ALOOKUP donors j = SOME (route,body) /\ rg_body_ok fs vs l B body /\
  EVERY (\s. SND s <> j \/ rg_agrees (rg_seam_ok fs vs l B) old donors s) seams ==>
  (AppReturns (LIST_TYPE NUM (23::rg_packet 2 j old fresh donors seams fs vs s pre post l r w a B))
     vat_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (22::rq_packet fs vs s pre (post ++ route) l r w a body B))
     vat_wire_v (LIST_TYPE NUM out))
Proof
  simp[worker_returns_exact,wire_request_growth,wire_request_move] >> strip_tac >>
  irule (METIS_PROVE [] “(x = y) ==> (x = z <=> y = z)”) >>
  irule (Q.INST [`row` |-> `(route,body)`] rg_fresh_local |> SIMP_RULE (srw_ss()) [rg_resume_def]) >>
  simp[]
QED

Theorem translated_growth_seam:
  AppReturns (LIST_TYPE NUM (23::rg_packet 0 query old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM [1]) /\ MEM (i,j) seams ==>
  (AppReturns (LIST_TYPE NUM (23::rg_packet 1 i old fresh donors seams fs vs s pre post l r w a B))
     vat_wire_v (LIST_TYPE NUM out) <=>
   AppReturns (LIST_TYPE NUM (23::rg_packet 2 j old fresh donors seams fs vs s pre post l r w a B))
     vat_wire_v (LIST_TYPE NUM out))
Proof simp[worker_returns_exact,wire_request_growth] >> metis_tac[rg_ready_seam_service]
QED

Theorem translated_growth_typed_receipt:
  (mode = 1 \/ mode = 2) /\
  AppReturns (LIST_TYPE NUM (23::rg_packet mode i old fresh donors seams fs vs s pre post l r w a B))
    vat_wire_v (LIST_TYPE NUM [1;k;src;dst;c;w0;w1;a0;a1;v]) ==>
  rc_sem_env (rc_admits fs) (rq_context l vs) (rq_env (a0::w0::c::src::vs)) /\
  rc_sem_type (rc_admits fs) (rq_env (a0::w0::c::src::vs)) B v /\
  rc_sem_env (rc_admits fs) (rq_context r vs) (rq_env (a1::w1::c::dst::vs)) /\
  MEM (src,k,w0) fs /\ MEM (2+src,k,a0) fs /\
  MEM (dst,k,w1) fs /\ MEM (2+dst,k,a1) fs
Proof
  disch_then (fn th => let
      val modes = CONJUNCT1 th
      val valid = MATCH_MP (DECIDE “(mode = 1n \/ mode = 2) ==> mode <= 2”) modes
      val receipt = SIMP_RULE (srw_ss()) [worker_returns_exact,wire_request_growth,valid] (CONJUNCT2 th)
    in ACCEPT_TAC (MATCH_MP rg_selected_typed_receipt (CONJ modes receipt)) end)
QED
