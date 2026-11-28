Theory continuationProbe
Ancestors continuationDiscriminator conversionSpineFusion list rich_list option pair arithmetic

(* Probe results are arbitrary observations of a continuation. In particular
   they may contain a complete interaction trace or a path-sensitive function
   of that trace. Finite signatures preserve the supplied probe order. *)
Definition cdp_signature_def:
  cdp_signature probes observe row = MAP (observe row) probes
End

Theorem cdp_signature_exact:
  !probes. cdp_signature probes observe x = cdp_signature probes observe y <=>
           !p. MEM p probes ==> observe x p = observe y p
Proof simp[cdp_signature_def,MAP_EQ_f]
QED

(* Return one actual separating row pair and the experiment that separates
   it. The nested searches short-circuit without allocating the cartesian
   product. They can be run on repeated or empty roster entries. *)
Definition cdp_search_def:
  cdp_search f [] = NONE /\
  cdp_search f (x::xs) =
    case f x of NONE => cdp_search f xs | SOME value => SOME value
End

Theorem cdp_search_none:
  !xs. cdp_search f xs = NONE <=> !x. MEM x xs ==> f x = NONE
Proof
  Induct >- simp[cdp_search_def] >> gen_tac >> Cases_on `f h` >> simp[cdp_search_def] >> metis_tac[NOT_SOME_NONE,SOME_11]
QED

Theorem cdp_search_sound:
  !xs r. cdp_search f xs = SOME r ==> ?x. MEM x xs /\ f x = SOME r
Proof
  Induct >- simp[cdp_search_def] >> rpt gen_tac >> Cases_on `f h` >> simp[cdp_search_def] >> metis_tac[NOT_SOME_NONE,SOME_11]
QED

Definition cdp_conflict_def:
  cdp_conflict rows chart observe probes =
    cdp_search (λx. cdp_search (λy.
      if chart x = chart y then cdp_search (λp.
        if observe x p = observe y p then NONE else SOME (x,y,p)) probes
      else NONE) rows) rows
End

Theorem cdp_conflict_none:
  cdp_conflict rows chart observe probes = NONE <=>
  !x y. MEM x rows /\ MEM y rows /\ chart x = chart y ==>
        cdp_signature probes observe x = cdp_signature probes observe y
Proof simp[cdp_conflict_def,cdp_search_none,cdp_signature_exact,AllCaseEqs()] >> metis_tac[]
QED

Theorem cdp_conflict_witness:
  cdp_conflict rows chart observe probes = SOME (x,y,p) ==>
  MEM x rows /\ MEM y rows /\ chart x = chart y /\ MEM p probes /\
  observe x p <> observe y p
Proof
  simp[cdp_conflict_def] >> disch_then (strip_assume_tac o MATCH_MP cdp_search_sound) >>
  fs[] >> qpat_x_assum `cdp_search _ _ = SOME _` (strip_assume_tac o MATCH_MP cdp_search_sound) >>
  fs[AllCaseEqs()] >>
  qpat_x_assum `cdp_search _ _ = SOME _` (strip_assume_tac o MATCH_MP cdp_search_sound) >>
  gvs[AllCaseEqs()]
QED

(* A complete pairwise separator is enough to assemble a finite separating
   set even when each resident has an unbounded family of future experiments.
   The selector supplies one *experiment*, not a Boolean comparison. *)
Definition cdp_pairs_def:
  cdp_pairs [] ys = [] /\
  cdp_pairs (x::xs) ys = MAP (λy. (x,y)) ys ++ cdp_pairs xs ys
End

Theorem cdp_pairs_mem[simp]:
  !xs. MEM (x,y) (cdp_pairs xs ys) <=> MEM x xs /\ MEM y ys
Proof Induct >> simp[cdp_pairs_def,MEM_MAP] >> metis_tac[]
QED

Theorem cdp_pairs_length[simp]:
  !xs. LENGTH (cdp_pairs xs ys) = LENGTH xs * LENGTH ys
Proof Induct >> simp[cdp_pairs_def,MULT_CLAUSES]
QED

Definition cdp_basis_def:
  cdp_basis rows chart separate =
    MAP THE (FILTER IS_SOME (MAP (λ(x,y). if chart x = chart y then separate x y else NONE)
                                (cdp_pairs rows rows)))
End

Theorem cdp_basis_mem:
  MEM p (cdp_basis rows chart separate) <=>
    ?x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\ separate x y = SOME p
Proof
  simp[cdp_basis_def,MEM_MAP,MEM_FILTER,EXISTS_PROD,IS_SOME_EXISTS] >>
  eq_tac >> strip_tac >> gvs[] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[THE_DEF]
QED

Theorem cdp_basis_bound:
  LENGTH (cdp_basis rows chart separate) <= LENGTH rows * LENGTH rows
Proof
  simp[cdp_basis_def] >>
  qmatch_goalsub_abbrev_tac `FILTER IS_SOME results` >>
  qspecl_then [`IS_SOME`,`results`] mp_tac LENGTH_FILTER_LEQ >>
  qunabbrev_tac `results` >> simp[]
QED

Theorem cdp_basis_complete:
  (!x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\
         (?p. observe x p <> observe y p) ==>
         ?p. separate x y = SOME p /\ observe x p <> observe y p) ==>
  !x y. MEM x rows /\ MEM y rows /\ chart x = chart y ==>
    (cdp_signature (cdp_basis rows chart separate) observe x =
     cdp_signature (cdp_basis rows chart separate) observe y <=>
     !p. observe x p = observe y p)
Proof simp[cdp_signature_exact,cdp_basis_mem] >> metis_tac[]
QED

(* Finite rosters always admit finite probe bases. This existence argument
   uses choice only to obtain the pairwise separator for arbitrary behaviour.
   The list construction above uses an executable separator whenever one is
   supplied. *)
Theorem cdp_basis_exists:
  ?probes. LENGTH probes <= LENGTH rows * LENGTH rows /\
    !x y. MEM x rows /\ MEM y rows /\ chart x = chart y ==>
      (cdp_signature probes observe x = cdp_signature probes observe y <=>
       !p. observe x p = observe y p)
Proof
  qabbrev_tac `sep = λx y. if ?p. observe x p <> observe y p
                         then SOME (@p. observe x p <> observe y p) else NONE` >>
  qexists_tac `cdp_basis rows chart sep` >> conj_tac >- MATCH_ACCEPT_TAC cdp_basis_bound >>
  match_mp_tac cdp_basis_complete >> rw[Abbr `sep`] >> metis_tac[SELECT_AX]
QED

(* Turn a finite roster of actual residual frames into compact local
   identifiers. Completeness of the separating producer upgrades equality
   on the selected probes to equality of all future interactive cuts. *)
Theorem cdp_basis_labels:
  (!x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\
         (?p. observe x p <> observe y p) ==>
         ?p. separate x y = SOME p /\ observe x p <> observe y p) ==>
  let signature = cdp_signature (cdp_basis rows chart separate) observe in
  !x y. MEM x rows /\ MEM y rows ==>
    ((chart x,cdi_label rows chart signature x) = (chart y,cdi_label rows chart signature y) <=>
     chart x = chart y /\ !p. observe x p = observe y p)
Proof
  disch_then (assume_tac o MATCH_MP cdp_basis_complete) >>
  pure_rewrite_tac[LET_THM] >> BETA_TAC >>
  rpt gen_tac >> strip_tac >> asm_simp_tac bool_ss [cdi_refined_exact] >>
  metis_tac[]
QED

Theorem cdp_residual_id:
  let obs = λrow. csf_trace cut step (frame row) in
  let signature = cdp_signature (cdp_basis rows chart separate) obs in
  (!x y. MEM x rows /\ MEM y rows /\ chart x = chart y /\
         ~csf_equivalent cut step (frame x) cut step (frame y) ==>
         ?p. separate x y = SOME p /\ obs x p <> obs y p) ==>
  !x y. MEM x rows /\ MEM y rows ==>
    ((chart x,cdi_label rows chart signature x) = (chart y,cdi_label rows chart signature y) <=>
      chart x = chart y /\ csf_equivalent cut step (frame x) cut step (frame y))
Proof
  qspecl_then [`rows`,`chart`,`separate`,`λrow. csf_trace cut step (frame row)`] mp_tac
    (Q.GENL [`rows`,`chart`,`separate`,`observe`] cdp_basis_labels) >>
  simp[LET_THM,csf_equivalent_def]
QED
