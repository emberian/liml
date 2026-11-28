Theory presentedClockPermutation
Ancestors chartSafetyArena list rich_list indexedLists sorting option arithmetic

(* The wire supplies one forward row per named generator.  Its inverse at
   each occurrence is the unique index carrying that occurrence. *)
Definition pcw_actions_def:
  pcw_actions n tables = EVERY (cg_perm_ok n n) tables
End

Definition pcw_inverses_def:
  pcw_inverses (tables:num list list) =
    MAP (λrow. GENLIST (λx. findi x row) (LENGTH row)) tables
End

(* Zero is the public off-domain default.  Admitted programs stay inside
   the roster; a lookup remains total on every incoming natural number. *)
Definition pcw_forward_def:
  pcw_forward (tables:num list list) g x =
    case oEL g tables of NONE => 0 | SOME row =>
      case oEL x row of NONE => 0 | SOME y => y
End

Definition pcw_backward_def:
  pcw_backward tables = pcw_forward (pcw_inverses tables)
End

Theorem pcw_actions_exact:
  pcw_actions n tables <=> EVERY (λp. PERM p (GENLIST I n)) tables
Proof
  simp[pcw_actions_def,EVERY_MEM,cg_perm_list,COUNT_LIST_GENLIST] >>
  metis_tac[PERM_LENGTH,LENGTH_GENLIST]
QED

Theorem pcw_forward_el:
  g < LENGTH tables /\ x < LENGTH (EL g tables) ==>
  pcw_forward tables g x = EL x (EL g tables)
Proof simp[pcw_forward_def,oEL_THM]
QED

Theorem pcw_backward_findi:
  g < LENGTH tables /\ x < LENGTH (EL g tables) ==>
  pcw_backward tables g x = findi x (EL g tables)
Proof simp[pcw_backward_def,pcw_forward_def,pcw_inverses_def,oEL_THM,EL_MAP,EL_GENLIST]
QED

Theorem pcw_actions_wf:
  pcw_actions n tables /\ g < LENGTH tables /\ x < n ==>
  pcw_forward tables g x < n /\ pcw_backward tables g x < n /\
  pcw_backward tables g (pcw_forward tables g x) = x /\
  pcw_forward tables g (pcw_backward tables g x) = x
Proof
  strip_tac >>
  `cg_perm_ok n n (EL g tables)` by metis_tac[pcw_actions_def,EVERY_EL] >>
  `LENGTH (EL g tables) = n /\ ALL_DISTINCT (EL g tables) /\
    MEM x (EL g tables) /\ EL x (EL g tables) < n` by
    (fs[cg_perm_ok_def,EVERY_MEM,MEM_COUNT_LIST] >> metis_tac[MEM_EL]) >>
  `findi x (EL g tables) < n` by metis_tac[MEM_findi] >>
  simp[pcw_forward_el,pcw_backward_findi,findi_EL,EL_findi]
QED
