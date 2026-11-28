Theory chartSafetySurveyChallenge
Ancestors chartSafetySurveyReduction chartSafetySurvey chartSafetyGame list rich_list arithmetic pair pred_set

(* Compress the challenges sufficient to expose an impossible mandate.
   Each currently selectable middle contributes its first missing endpoint.
   These are questions the callback can actually be asked. *)
Definition csq_candidates_def:
  csq_candidates m first fixed = FILTER (λj. first j /\ fixed j) (GENLIST I m)
End

Definition csq_bad_def:
  csq_bad n direct cover j = FIND (λk. direct k /\ ~cover j k) (GENLIST I n)
End

Definition csq_challenge_def:
  csq_challenge n direct cover j = (case csq_bad n direct cover j of NONE => n | SOME k => k)
End

Definition csq_basis_def:
  csq_basis m n first direct cover fixed =
    MAP (csq_challenge n direct cover)
        (csq_candidates m first fixed)
End

Theorem csq_candidate:
  MEM j (csq_candidates m first fixed) <=> j < m /\ first j /\ fixed j
Proof simp[csq_candidates_def,MEM_FILTER,MEM_GENLIST] >> metis_tac[]
QED

Triviality csq_find_some:
  !xs. (FIND P xs = NONE <=> !x. MEM x xs ==> ~P x) /\
       (!x. FIND P xs = SOME x ==> MEM x xs /\ P x)
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Theorem csq_bad_iff:
  (csq_bad n direct cover j = NONE <=> !k. k < n /\ direct k ==> cover j k) /\
  (!k. csq_bad n direct cover j = SOME k ==> k < n /\ direct k /\ ~cover j k)
Proof
  mp_tac (Q.ISPECL [`λk:num. direct k /\ ~cover j k`, `GENLIST I n`] (Q.GEN `P` csq_find_some)) >>
  simp[csq_bad_def,MEM_GENLIST] >> metis_tac[]
QED

Theorem csq_witness:
  MEM j (csq_candidates m first fixed) /\ ~MEM 0 (cs_solve (csu_game m n first direct cover fixed)) ==>
  let k = csq_challenge n direct cover j in k < n /\ direct k /\ ~cover j k
Proof
  simp[csq_challenge_def,csu_ready_iff,csq_candidate,LET_THM] >> strip_tac >>
  Cases_on `csq_bad n direct cover j` >> simp[] >| [
    fs[csq_bad_iff] >> metis_tac[],
    drule (CONJUNCT2 csq_bad_iff) >> simp[]]
QED

Theorem csq_basis_size:
  LENGTH (csq_basis m n first direct cover fixed) = LENGTH (csq_candidates m first fixed)
Proof simp[csq_basis_def]
QED

Theorem csq_basis_exact:
  let basis = csq_basis m n first direct cover fixed in
  ~MEM 0 (cs_solve (csu_game m n first direct cover fixed)) <=>
    EVERY (λk. k < n /\ direct k) basis /\
    ~MEM 0 (cs_solve (csu_game m n first (λk. MEM k basis) cover fixed))
Proof
  simp[LET_THM] >> eq_tac >| [
    strip_tac >>
    `!j. MEM j (csq_candidates m first fixed) ==>
        csq_challenge n direct cover j < n /\ direct (csq_challenge n direct cover j) /\
        ~cover j (csq_challenge n direct cover j)` by metis_tac[SIMP_RULE (srw_ss()) [LET_THM] csq_witness] >>
    conj_tac >| [
      simp[csq_basis_def,EVERY_MEM,MEM_MAP,PULL_EXISTS] >> metis_tac[],
      rewrite_tac[csu_ready_iff] >> strip_tac >>
      `MEM j (csq_candidates m first fixed)` by simp[csq_candidate] >>
      `MEM (csq_challenge n direct cover j) (csq_basis m n first direct cover fixed)` by
        (simp[csq_basis_def,MEM_MAP] >> metis_tac[]) >> metis_tac[]],
    simp[csu_ready_iff,EVERY_MEM] >> metis_tac[]]
QED

(* The size bound is attained: middle j grants every call except its
   own numbered endpoint. A set of probes loses exactly if it includes
   every physical endpoint, even though every smaller menu wins. *)
Theorem csq_bound_sharp:
  ~MEM 0 (cs_solve (csu_game m m (K T) (λk. MEM k probes) (λj k. j <> k) (K T))) <=>
  !j. j < m ==> MEM j probes
Proof simp[csu_ready_iff] >> metis_tac[]
QED

(* A diagnostic on the candidates of the original checked chart. The
   extracted questions are actual permissions at that cut. Keeping just
   these questions need not define a new chart-invariant policy. *)
Theorem csq_checked_basis:
  cg_check (csur_table m n first direct cover) charts winning policy ranks ==>
  let fixed = cg_stable (csur_table m n first direct cover) charts 0;
      basis = csq_basis m n first direct cover fixed
  in (~MEM 0 winning <=> EVERY (λk. k < n /\ direct k) basis /\
         ~MEM 0 (cs_solve (csu_game m n first (λk. MEM k basis) cover fixed)))
Proof
  simp[cg_check_def,cg_solution_exact,csur_reduction,LET_THM] >> rpt strip_tac >>
  metis_tac[SIMP_RULE (srw_ss()) [LET_THM] csq_basis_exact]
QED
