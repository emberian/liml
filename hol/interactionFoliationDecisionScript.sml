Theory interactionFoliationDecision
Ancestors interactionFoliationProbe list pair option

Definition ifd_pairs_def:
  ifd_pairs inputs visible = FLAT (MAP (λa. MAP (λv. (a,v)) visible) inputs)
End

Theorem ifd_pairs_mem:
  MEM (a,v) (ifd_pairs inputs visible) <=> MEM a inputs /\ MEM v visible
Proof simp[ifd_pairs_def,MEM_FLAT,MEM_MAP,PULL_EXISTS]
QED

Definition ifd_first_def:
  ifd_first g l h m inputs visible =
    case FIND (λv. l v <> m v) visible of
      SOME v => SOME ([],v)
    | NONE =>
        OPTION_MAP (λ(a,v). ([a],v))
          (FIND (λ(a,v). ifp_fire g l a v <> ifp_fire h m a v) (ifd_pairs inputs visible))
End

Triviality ifd_no_hit:
  !items. FIND p items = NONE <=> !r. MEM r items ==> ~p r
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED

Triviality ifd_hit:
  !items r. FIND p items = SOME r ==> MEM r items /\ p r
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem ifd_exact:
  ifd_first g l h m inputs visible = NONE <=>
    ifp_agree (λa. MEM a inputs) (λv. MEM v visible) g l h m
Proof
  simp[ifd_first_def,ifp_one_probe_complete] >>
  Cases_on `FIND (λv. l v <> m v) visible` >>
  fs[ifd_no_hit,FORALL_PROD,ifd_pairs_mem] >>
  imp_res_tac ifd_hit >> fs[] >> metis_tac[]
QED

Theorem ifd_witness:
  ifd_first g l h m inputs visible = SOME (word,v) ==>
    LENGTH word <= 1 /\ EVERY (λa. MEM a inputs) word /\ MEM v visible /\
    ifp_run g l word v <> ifp_run h m word v /\
    (word <> [] ==> !u. MEM u visible ==> (l u <=> m u))
Proof
  simp[ifd_first_def] >>
  Cases_on `FIND (λv. l v <> m v) visible` >>
  gvs[ifd_no_hit] >>
  Cases_on `FIND (λ(a,v). ifp_fire g l a v <> ifp_fire h m a v) (ifd_pairs inputs visible)` >>
  simp[] >> rpt (pairarg_tac >> gvs[]) >>
  rw[] >> gvs[ifp_run_def] >> imp_res_tac ifd_hit >> gvs[ifd_pairs_mem]
QED
