Theory derivedQueryDag
Ancestors
  derivedQueryCitation list option pair arithmetic pred_set

(* A row names preceding rows by position, as in a transported query
   image. Multiple premise occurrences can cite the same preceding row.
   The caller supplies the statement actually established during replay. *)
Definition qd_add_def:
  qd_add tag pool prior (s,origin:num list,indices:num list) =
    let trees = MAP (λj. FST (EL j prior)) indices;
        ids = MAP (λj. SND (EL j prior)) indices;
        row = (s,origin,ids)
    in if EVERY (λj. j < LENGTH prior) indices /\ qc_held tag pool row then
         SOME (prior ++ [(QCNode s origin trees, qc_proof_id tag row)])
       else NONE
End

Definition qd_load_def:
  qd_load tag pool prior [] = SOME prior /\
  qd_load tag pool prior (seed::seeds) =
    case qd_add tag pool prior seed of NONE => NONE
    | SOME more => qd_load tag pool more seeds
End

Definition qd_certified_def:
  qd_certified tag pool height seen <=>
    !t i. MEM (t,i) seen ==> qc_realizes tag pool height t i
End

Theorem qd_step_height:
  !n t ref. qc_realizes tag pool n t ref ==> qc_realizes tag pool (SUC n) t ref
Proof
  Induct >- simp[qc_realizes_def] >>
  Cases_on `t` >> simp[qc_realizes_def] >> rpt strip_tac >>
  qexists_tac `ids` >> simp[] >> irule LIST_REL_mono >>
  qexists_tac `λt i. qc_realizes tag pool n t i` >> simp[]
QED

Triviality qd_premises:
  qd_certified tag pool n prior /\ EVERY (λi. i < LENGTH prior) indices ==>
   LIST_REL (qc_realizes tag pool n)
     (MAP (λj. FST (EL j prior)) indices)
     (MAP (λj. SND (EL j prior)) indices)
Proof
  rw[qd_certified_def,LIST_REL_EL_EQN,EVERY_EL,EL_MAP] >>
  `EL n' indices < LENGTH prior` by simp[] >>
  Cases_on `EL (EL n' indices) prior` >> gvs[] >>
  first_x_assum irule >> metis_tac[MEM_EL]
QED

Triviality qd_push:
  qd_certified tag pool n prior /\ qc_realizes tag pool (SUC n) t i ==>
  qd_certified tag pool (SUC n) (prior ++ [(t,i)])
Proof
  rw[qd_certified_def] >> gvs[] >> metis_tac[qd_step_height]
QED

Theorem qd_add_sound:
  qd_certified tag pool n prior /\ qd_add tag pool prior seed = SOME more ==>
  qd_certified tag pool (SUC n) more
Proof
  PairCases_on `seed` >> simp[qd_add_def] >>
  strip_tac >> gvs[] >> irule qd_push >> simp[] >>
  simp[qc_realizes_def] >>
  qexists_tac `MAP (λj. SND (EL j prior)) seed2` >>
  simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> irule qd_premises >> simp[]
QED

Theorem qd_load_sound:
  !seeds prior out n. qd_certified tag pool n prior /\ qd_load tag pool prior seeds = SOME out ==>
                      qd_certified tag pool (n + LENGTH seeds) out
Proof
  Induct >> simp[qd_load_def] >> rpt gen_tac >>
  Cases_on `qd_add tag pool prior h` >> simp[] >> strip_tac >>
  `qd_certified tag pool (SUC n) x` by metis_tac[qd_add_sound] >>
  `n + SUC (LENGTH seeds) = SUC n + LENGTH seeds` by decide_tac >>
  metis_tac[]
QED

(* Each graph may have its own order, heap identities, and amount of sharing.
   Compare any two roots through the checked common pool of payloads. *)
Theorem qd_dag_identity:
  qc_unique tag pool /\ qd_load tag pool [] left = SOME outL /\
  qd_load tag pool [] right = SOME outR /\ MEM (t,i) outL /\ MEM (u,j) outR ==>
    (i = j <=> t = u)
Proof
  strip_tac >>
  `qd_certified tag pool 0 []` by simp[qd_certified_def] >>
  `qd_certified tag pool (0 + LENGTH left) outL` by metis_tac[qd_load_sound] >>
  `qd_certified tag pool (0 + LENGTH right) outR` by metis_tac[qd_load_sound] >>
  fs[qd_certified_def] >>
  metis_tac[qc_tree_exact]
QED

(* Register the first vat's records from empty storage and check all receiving
   records against them. Accepted checks discharge the local collision premise. *)
Theorem qd_registered_identity:
  let pool = set (old ++ new) in
  IS_SOME (qc_register tag [] (old ++ new)) /\
  qd_load tag pool [] left = SOME outL /\ qd_load tag pool [] right = SOME outR /\
  MEM (t,i) outL /\ MEM (u,j) outR ==> (i = j <=> t = u)
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  `qc_unique tag (set [])` by simp[qc_unique_def] >>
  `IS_SOME (qc_register tag [] (old ++ new)) <=>
   qc_unique tag (set (old ++ new) UNION set [])` by metis_tac[qc_register_exact] >>
  gvs[] >> metis_tac[qd_dag_identity]
QED
