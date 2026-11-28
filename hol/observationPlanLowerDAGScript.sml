Theory observationPlanLowerDAG
Ancestors observationPlanLower sectionRouteStrategy observationPlanCheck list rich_list option pair arithmetic

(* Gather all proposals for a budget. Proposals need neither a prescribed
   order nor globally unique coordinates. An absent layer has no proposals. *)
Definition opld_batch_def:
  (opld_batch d [] = []) /\
  (opld_batch d (row::rows) =
    case row of
      b::mask::ws => if b = d then (mask,ws)::opld_batch d rows else opld_batch d rows
    | _ => opld_batch d rows)
End
Theorem opld_batch_mem:
  !cert. MEM (m,ws) (opld_batch d cert) <=> MEM (d::m::ws) cert
Proof
  Induct >> simp[opld_batch_def] >> gen_tac >>
  Cases_on `h` >> simp[opld_batch_def] >> Cases_on `t` >> simp[] >> rw[] >> simp[] >> metis_tac[]
QED

Definition opld_known_def:
  (opld_known 0 read rows keys previous ws <=> ~opl_terminal rows ws) /\
  (opld_known (SUC d) read rows keys previous ws <=>
    MEM ws previous \/
    (~opl_terminal rows ws /\ EVERY (λk. ~srs_split read k ws) keys))
End
Definition opld_next_def:
  opld_next d read rows keys previous batch =
    MAP SND (FILTER (λ(m,ws).
      ~opl_terminal rows ws /\ EVERY (λk. ~srs_split read k ws \/
        opld_known d read rows keys previous (srs_part read k (op_bit k m) ws)) keys) batch)
End
(* Each nonempty layer checks its proposed states against a finished
   table for the preceding budget. A missing layer short-circuits, so an
   arbitrary budget with a short certificate cannot impose a long descent. *)
Definition opld_layer_def:
  (opld_layer 0 read rows keys cert = []) /\
  (opld_layer (SUC d) read rows keys cert =
    let batch = opld_batch (SUC d) cert in
      if batch = [] then []
      else opld_next d read rows keys (opld_layer d read rows keys cert) batch)
End
Theorem opld_layer_empty:
  opld_batch (SUC d) cert = [] ==> opld_layer (SUC d) read rows keys cert = []
Proof simp[opld_layer_def]
QED
Theorem opld_layer_mem:
  MEM ws (opld_layer (SUC d) read rows keys cert) <=>
   ~opl_terminal rows ws /\ ?m. MEM (SUC d::m::ws) cert /\
     EVERY (λk. ~srs_split read k ws \/ opld_known d read rows keys
       (opld_layer d read rows keys cert) (srs_part read k (op_bit k m) ws)) keys
Proof
  `opld_layer (SUC d) read rows keys cert =
    opld_next d read rows keys (opld_layer d read rows keys cert) (opld_batch (SUC d) cert)`
   by (simp[opld_layer_def] >> rw[opld_next_def] >> simp[]) >>
  pop_assum SUBST1_TAC >>
  simp[opld_next_def,MEM_MAP,MEM_FILTER,EXISTS_PROD,opld_batch_mem] >> metis_tac[]
QED
Theorem opld_refinement:
  !d ws. opld_known d read rows keys (opld_layer d read rows keys cert) ws <=>
         opl_refute d read rows keys cert ws
Proof
  Induct >- simp[opld_known_def,opl_refute_def] >>
  gen_tac >> once_rewrite_tac[opl_refute_def] >>
  simp[opld_known_def,opld_layer_mem,opl_at_exists] >> metis_tac[]
QED

Definition opld_check_partial_def:
  opld_check_partial n rows present depth cert <=>
    LENGTH rows = 2 ** n /\ opl_allowed n present /\ EVERY (opl_node_ok n) cert /\
    case depth of 0 => T
    | SUC d => opld_known d op_bit rows (COUNT_LIST n)
                 (opld_layer d op_bit rows (COUNT_LIST n) cert) present
End
Definition opld_check_def:
  opld_check n rows depth cert <=>
     opld_check_partial n rows (COUNT_LIST (LENGTH rows)) depth cert
End
Theorem opld_partial_exact:
  opld_check_partial n rows present depth cert <=> opl_check_partial n rows present depth cert
Proof Cases_on `depth` >> simp[opld_check_partial_def,opl_check_partial_def,opld_refinement]
QED
Theorem opld_full_exact:
  opld_check n rows depth cert <=> opl_check n rows depth cert
Proof simp[opld_check_def,opl_check_def,opld_partial_exact]
QED

(* Count candidate rows dispatched to the expensive partition checks
   by all positive layers up to the claim. Skipping a missing layer
   can only decrease this count. Searching the lists remains a separate
   cost. Even duplicate proposals are charged once per input occurrence. *)
Definition opld_jobs_def:
  (opld_jobs 0 cert = 0) /\
  (opld_jobs (SUC d) cert = LENGTH (opld_batch (SUC d) cert) + opld_jobs d cert)
End
Triviality opld_jobs_nil:
  !d. opld_jobs d [] = 0
Proof Induct >> simp[opld_jobs_def,opld_batch_def]
QED
Triviality opld_jobs_short:
  !d. opld_jobs d ([]::cert) = opld_jobs d cert /\
      opld_jobs d ([b]::cert) = opld_jobs d cert
Proof Induct >> simp[opld_jobs_def,opld_batch_def]
QED
Triviality opld_jobs_entry:
  !d. opld_jobs d ((b::m::ws)::cert) =
      (if 0 < b /\ b <= d then 1 else 0) + opld_jobs d cert
Proof
  Induct >> simp[opld_jobs_def,opld_batch_def] >>
  rpt (IF_CASES_TAC >> fs[]) >> decide_tac
QED
Theorem opld_candidate_bound:
  !cert. opld_jobs d cert <= LENGTH cert
Proof
  Induct >> simp[opld_jobs_nil] >> gen_tac >> Cases_on `h` >> simp[opld_jobs_short] >>
  Cases_on `t` >> simp[opld_jobs_short,opld_jobs_entry] >> rw[] >> decide_tac
QED
