Theory observationJointCommitment
Ancestors observationJointDialogue observationJointLanding list pair arithmetic option

(* If finite-horizon commitments exist for every horizon over a finite
   target roster, some single occurrence already works for all horizons.
   The choice can depend on the public cut, but never on the next caller. *)
Triviality ojc_finite_core:
  (!j k n. k <= n /\ P j n ==> P j k) ==>
  !dst. ((!n. ?j. MEM j dst /\ P j n) <=> ?j. MEM j dst /\ !n. P j n)
Proof
  strip_tac >> Induct >- simp[] >>
  gen_tac >> simp[] >> eq_tac >- (
    strip_tac >> Cases_on `!n. P h n` >- metis_tac[] >>
    `?b. ~P h b` by metis_tac[] >>
    `!k. ?j. MEM j dst /\ P j k` by (
      gen_tac >>
      qpat_x_assum `!n. ?j. _` (qspec_then `k+b` strip_assume_tac) >>
      `b <= k+b /\ k <= k+b` by decide_tac >> metis_tac[]) >>
    metis_tac[]) >>
  metis_tac[]
QED

Theorem ojc_depth_monotone:
  k <= n /\ MEM j (ojd_lands n menu read finish see close allow origins dst tape) ==>
  MEM j (ojd_lands k menu read finish see close allow origins dst tape)
Proof simp[ojd_physical_landing] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem ojc_unbounded_commitment:
  (!n. ?j. MEM j (ojd_lands n menu read finish see close allow origins dst tape)) <=>
  ?j. MEM j dst /\ ojd_replays menu (see j) [] tape /\
      !i. MEM i origins ==> allow i j /\
          !asks. ojd_play asks menu (read i) (finish i) tape =
                 ojd_play asks menu (see j) (close j) tape
Proof
  mp_tac (Q.INST [`P` |-> `λj n. MEM j (ojd_lands n menu read finish see close allow origins dst tape)`]
              ojc_finite_core) >> BETA_TAC >>
  impl_tac >- metis_tac[ojc_depth_monotone] >>
  disch_then (qspec_then `dst` mp_tac) >>
  simp[ojd_physical_landing] >> metis_tac[LESS_EQ_REFL]
QED

(* At this port the caller can ask left or right once. Its reply closes
   the public menu. Each run individually has an implementation. There
   is no preselected target occurrence that works for both possible callers. *)
Definition ojc_menu_def:
  ojc_menu h = if h = [] then [F;T] else []
End

Triviality ojc_closed:
  !asks h. h <> [] ==> ojd_play asks ojc_menu read (K ()) h = ([],())
Proof Cases >> rpt strip_tac >> simp[ojd_play_def,ojc_menu_def] >> BasicProvers.TOP_CASE_TAC >> simp[]
QED

Theorem ojc_each_caller:
  !asks. ?j:bool.
    ojd_play asks ojc_menu (λh q. T) (K ()) [] =
    ojd_play asks ojc_menu (λh q. j = q) (K ()) []
Proof
  Cases >> simp[ojd_play_def] >> Cases_on `h []` >> simp[] >>
  qexists_tac `x` >> Cases_on `x` >>
  simp[LET_THM,ojc_menu_def,ojc_closed,ojd_cons_def]
QED

Theorem ojc_no_committed_row:
  !j:bool. ~ojd_same 1 ojc_menu (λh q. T) (K ()) (λh q. j = q) (K ()) []
Proof Cases >> EVAL_TAC
QED

(* Every physical source now has its own persistent matching row, but
   both sources are stored under one public key. Committing a row before
   the first reply fails. Reopening the same image after the reply has
   narrowed the source posterior and admits exactly its matching row. *)
Definition ojc_read_def:
  ojc_read i h (q:unit) = (i = 1n)
End

Theorem ojc_after_public_reply:
  ojl_open 1 (K [()]) ojc_read (K (K ())) ojc_read (K (K ())) (K (K T)) (K ()) ()
           [0;1] [0;1] [] = OJLGuard /\
  ojl_open 1 (K [()]) ojc_read (K (K ())) ojc_read (K (K ())) (K (K T)) (K ()) ()
           [0;1] [0;1] [((),T)] = OJLReady [1] /\
  ojl_open 1 (K [()]) ojc_read (K (K ())) ojc_read (K (K ())) (K (K T)) (K ()) ()
           [0;1] [0;1] [((),F)] = OJLReady [0]
Proof EVAL_TAC
QED
