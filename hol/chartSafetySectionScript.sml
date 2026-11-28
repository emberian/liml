Theory chartSafetySection
Ancestors list rich_list option arithmetic pair

(* The first reachable state in enumeration order is a common representative.
   The choice of a move is made there just once for the entire base orbit. *)
Definition cgs_root_def:
  cgs_root n reaches s = THE (FIND (reaches s) (COUNT_LIST n))
End

Triviality cgs_find_some:
  !xs b. FIND p xs = SOME b ==> MEM b xs /\ p b
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[]
QED

Theorem cgs_find_none:
  !xs. FIND p xs = NONE <=> !b. MEM b xs ==> ~p b
Proof Induct >> simp[FIND_thm] >> metis_tac[]
QED

Theorem cgs_root_member:
  s < n /\ reaches s s ==>
    cgs_root n reaches s < n /\ reaches s (cgs_root n reaches s)
Proof
  rw[cgs_root_def] >> Cases_on `FIND (reaches s) (COUNT_LIST n)` >>
  gvs[cgs_find_none,MEM_COUNT_LIST] >> metis_tac[cgs_find_some,MEM_COUNT_LIST]
QED

Theorem cgs_root_common:
  (!r. reaches s r <=> reaches t r) ==>
    cgs_root n reaches s = cgs_root n reaches t
Proof strip_tac >> `reaches s = reaches t` by simp[FUN_EQ_THM] >> simp[cgs_root_def]
QED

Theorem cgs_find_unique:
  (?!b. b < n /\ p b) ==>
    (FIND p (COUNT_LIST n) = SOME a <=> a < n /\ p a)
Proof
  simp[EXISTS_UNIQUE_THM] >> strip_tac >>
  Cases_on `FIND p (COUNT_LIST n)` >>
  gvs[cgs_find_none,MEM_COUNT_LIST] >> metis_tac[cgs_find_some,MEM_COUNT_LIST]
QED

(* An executable lookup in the chosen root action's component; no agreement
   between the independent local menu orders is needed. *)
Definition cgs_lookup_def:
  cgs_lookup arity reaches root seed s =
    case seed (root s) of
      NONE => NONE
    | SOME a => FIND (reaches (root s) a s) (COUNT_LIST (arity s))
End

Theorem cgs_lookup_at:
  seed (root s) = SOME a /\ (?!b. b < arity s /\ reaches (root s) a s b) ==>
   (cgs_lookup arity reaches root seed s = SOME b <=>
    b < arity s /\ reaches (root s) a s b)
Proof simp[cgs_lookup_def,cgs_find_unique]
QED

Theorem cgs_lookup_good:
  seed (root s) = SOME a /\
  (?!b. b < arity s /\ reaches (root s) a s b) /\
  (!b. b < arity s /\ reaches (root s) a s b ==> good s b) ==>
    ?b. cgs_lookup arity reaches root seed s = SOME b /\ good s b
Proof
  strip_tac >>
  drule_all cgs_lookup_at >> strip_tac >>
  fs[EXISTS_UNIQUE_THM] >> metis_tac[]
QED

Theorem cgs_lookup_parallel:
  root s = root t /\ seed (root s) = SOME a /\
  (?!b. b < arity s /\ reaches (root s) a s b) /\
  (?!b. b < arity t /\ reaches (root s) a t b) /\
  i < arity s /\ j < arity t /\
  (reaches (root s) a s i <=> reaches (root s) a t j) ==>
    (cgs_lookup arity reaches root seed s = SOME i <=>
     cgs_lookup arity reaches root seed t = SOME j)
Proof
  strip_tac >>
  `(cgs_lookup arity reaches root seed s = SOME i <=>
    i < arity s /\ reaches (root s) a s i)` by (irule cgs_lookup_at >> simp[]) >>
  `(cgs_lookup arity reaches root seed t = SOME j <=>
    j < arity t /\ reaches (root t) a t j)` by (irule cgs_lookup_at >> metis_tac[]) >>
  metis_tac[]
QED

(* These local tests quantify over a single root action and a single edge.
   The conclusion supplies the same positional function to both laws. *)
Theorem cgs_global_section:
  (!s. live s ==> ?a. seed (root s) = SOME a) /\
  (!s a. live s /\ seed (root s) = SOME a ==>
       ?!b. b < arity s /\ reaches (root s) a s b) /\
  (!s a b. live s /\ seed (root s) = SOME a /\
       b < arity s /\ reaches (root s) a s b ==> good s b) /\
  (!s i t j. live s /\ edge s i t j ==>
       live t /\ root s = root t /\ i < arity s /\ j < arity t /\
       !r a. (reaches r a s i <=> reaches r a t j)) ==>
  (!s. live s ==> ?b. cgs_lookup arity reaches root seed s = SOME b /\ good s b) /\
  (!s i t j. live s /\ edge s i t j ==>
       (cgs_lookup arity reaches root seed s = SOME i <=>
        cgs_lookup arity reaches root seed t = SOME j))
Proof
  strip_tac >> conj_tac
  >- (gen_tac >> strip_tac >> irule cgs_lookup_good >>
      `?a. seed (root s) = SOME a` by metis_tac[] >>
      qexists_tac `a` >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!s i t j. _` (qspecl_then [`s`,`i`,`t`,`j`] mp_tac) >>
  simp[] >> strip_tac >> `?a. seed (root s) = SOME a` by metis_tac[] >>
  irule cgs_lookup_parallel >> asm_rewrite_tac[] >> qexists_tac `a` >> metis_tac[]
QED
