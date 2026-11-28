Theory scopedObserverPolicy
Ancestors scopedOperationProgram scopedReplyFamily list option pair numpair arithmetic

(* Python orders the nine Nat parameters by lexical name before building its
   VM cells. Evidence follows these cells: the actual outer eight-word return
   is evidence row zero, and its chronological journal occupies later rows. *)
Definition sop_coords_def:
  sop_coords active missing row i (site,r,q,v) =
    [active; EL 6 row; i; missing; q; EL 7 row; r; site; v]
End

Theorem sop_receipt_coords:
  sop_coords active missing [c;b;s;w;root;method;arg;answer] i (site,r,q,v) =
    [active;arg;i;missing;q;answer;r;site;v]
Proof EVAL_TAC
QED

Definition sop_grade_def:
  sop_grade eval policy cells rows =
    case so_run_with eval cells rows [] policy of
      SOValue (SOPair SOBool SONat) n =>
        (if nfst n <= 1 then SOME (nfst n = 1,nsnd n) else NONE)
    | _ => NONE
End

Theorem sop_grade_exact:
  sop_grade eval policy cells rows = SOME (eligible,priority) <=>
    so_run_with eval cells rows [] policy =
      SOValue (SOPair SOBool SONat) (npair (if eligible then 1 else 0) priority)
Proof
  Cases_on `so_run_with eval cells rows [] policy` >> simp[sop_grade_def] >>
  Cases_on `s` >> simp[] >> Cases_on `s'` >> simp[] >> Cases_on `s0` >> simp[] >>
  mp_tac (Q.SPEC `n` npair_cases) >> strip_tac >> gvs[] >>
  Cases_on `eligible` >> rw[] >> gvs[] >> decide_tac
QED

(* A skipped or ineligible site yields SOME NONE. A fault aborts the whole
   ranking, even if another eligible observation has already been reached. *)
Definition sop_collect_def:
  sop_collect f [] = SOME [] /\
  sop_collect f (i::is) = OPTION_BIND (f i)
    (\choice. OPTION_MAP (\xs. case choice of NONE => xs | SOME x => x::xs)
                         (sop_collect f is))
End

Theorem sop_collect_member:
  !is xs. sop_collect f is = SOME xs ==>
    (MEM x xs <=> ?i. MEM i is /\ f i = SOME (SOME x))
Proof
  Induct >> simp[sop_collect_def] >> rpt gen_tac >>
  Cases_on `f h` >> Cases_on `sop_collect f is` >> simp[] >>
  Cases_on `x'` >> gvs[] >> metis_tac[optionTheory.option_CLAUSES]
QED

Theorem sop_collect_defined:
  !is. IS_SOME (sop_collect f is) <=> EVERY (\i. IS_SOME (f i)) is
Proof
  Induct >> simp[sop_collect_def] >> gen_tac >>
  Cases_on `f h` >> Cases_on `sop_collect f is` >> gvs[]
QED

Definition sop_score_def:
  sop_score eval policy row journal slots missing i =
    let slot = EL i slots in
      if MEM (SND slot) missing then
        OPTION_MAP (\(eligible,priority).
          if eligible then SOME (priority,i,FST slot,SND slot) else NONE)
         (sop_grade eval policy
           (sop_coords (LENGTH slots) (LENGTH (nub missing)) row i slot) (row::journal))
      else SOME NONE
End

Definition sop_candidates_def:
  sop_candidates eval policy row journal slots missing =
    sop_collect (sop_score eval policy row journal slots missing) (GENLIST I (LENGTH slots))
End

Triviality sop_choose_exact:
  OPTION_MAP (\(eligible,pr). if eligible then SOME (pr,k,site,g) else NONE) opt =
    SOME (SOME (priority,i,other,fact)) <=>
  k = i /\ site = other /\ g = fact /\ opt = SOME (T,priority)
Proof
  Cases_on `opt` >> simp[] >> Cases_on `x` >> Cases_on `q` >> simp[] >> metis_tac[]
QED

Triviality sop_score_exact:
  sop_score eval p row j slots missing k = SOME (SOME (priority,i,site,g)) <=>
  k=i /\ EL k slots = (site,g) /\ MEM g missing /\
  sop_grade eval p (sop_coords (LENGTH slots) (LENGTH (nub missing)) row k (EL k slots))
    (row::j) = SOME(T,priority)
Proof
  Cases_on `EL k slots` >> simp[sop_score_def,LET_THM] >> rw[sop_choose_exact] >>
  metis_tac[]
QED

Theorem sop_candidates_exact:
  sop_candidates eval policy row journal slots missing = SOME accepted ==>
  (MEM (priority,i,site,g) accepted <=>
    i < LENGTH slots /\ EL i slots = (site,g) /\ MEM g missing /\
    so_run_with eval (sop_coords (LENGTH slots) (LENGTH (nub missing)) row i (site,g))
      (row::journal) [] policy = SOValue (SOPair SOBool SONat) (npair 1 priority))
Proof
  simp[sop_candidates_def] >> strip_tac >> imp_res_tac sop_collect_member >>
  asm_rewrite_tac[] >> simp[MEM_GENLIST,sop_score_exact,sop_grade_exact] >>
  eq_tac >> rw[] >> gvs[]
QED
