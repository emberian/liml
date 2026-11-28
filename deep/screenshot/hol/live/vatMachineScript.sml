(*
  A vat from a pure turn function.

  `vat_of step s` is the interaction tree of a vat whose whole behaviour is
  a function  step : state -> record -> state # outputs : it asks for a
  record through the journaling discipline (jget; or recv then jput), emits
  the outputs of the turn one by one, and asks again.  It follows the
  discipline (vat_of_vat_tree), and a run of it on a list of records emits
  the turn function folded over them (mrun_vat_of).

  Two uses.  A resident written as a HOL function is a vat of the system
  (vatSys) with no further proof, so the cut and cluster theorems apply to
  it.  And small machines give the counterexamples in vatLive.
*)
Theory vatMachine
Ancestors
  itree itreeResidual ffi words vatNode vatSys
Libs
  preamble

Datatype:
  mseed = Idle 'st
        | Rcv 'st (word8 list)
        | Put 'st (word8 list)
        | Out 'st (word8 list list)
End

Definition after_def:
  after (s:'st, os:word8 list list) = if os = [] then Idle s else Out s os
End

Definition mnext_def:
  mnext step (Idle (s:'st)) =
    Vis' (ExtCall «jget», [], REPLICATE 64 (0w:word8))
      (λa. case a of
           | INR r => if HD r = 1w then after (step s r) else Rcv s r
           | INL (e:ffi_outcome) => Idle s) ∧
  mnext step (Rcv s r0) =
    Vis' (ExtCall «recv», [], r0)
      (λa. case a of
           | INR (x::q) => Put s q
           | _ => Idle s) ∧
  mnext step (Put s q) =
    Vis' (ExtCall «jput», 1w::q, []) (λa. after (step s (1w::q))) ∧
  mnext step (Out s os) =
    (case os of
     | [] => Div'
     | x::t => Vis' (ExtCall «emit», x, []) (λa. after (s, t)))
End

Definition vat_of_def:
  vat_of step (s:'st) = (itree_unfold (mnext step) (Idle s) : 'r vtree)
End

Theorem unfold_idle:
  (itree_unfold (mnext step) (Idle (s:'st)) : 'r vtree) =
    Vis (ExtCall «jget», [], REPLICATE 64 0w)
      (λa. itree_unfold (mnext step)
             (case a of
              | INR r => if HD r = 1w then after (step s r) else Rcv s r
              | INL e => Idle s))
Proof
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem unfold_rcv:
  (itree_unfold (mnext step) (Rcv (s:'st) r0) : 'r vtree) =
    Vis (ExtCall «recv», [], r0)
      (λa. itree_unfold (mnext step)
             (case a of INR (x::q) => Put s q | _ => Idle s))
Proof
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem unfold_put:
  (itree_unfold (mnext step) (Put (s:'st) q) : 'r vtree) =
    Vis (ExtCall «jput», 1w::q, [])
      (λa. itree_unfold (mnext step) (after (step s (1w::q))))
Proof
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem unfold_out:
  (itree_unfold (mnext step) (Out (s:'st) (x::t)) : 'r vtree) =
    Vis (ExtCall «emit», x, [])
      (λa. itree_unfold (mnext step) (after (s, t)))
Proof
  simp[Once itree_unfold, mnext_def, combinTheory.o_DEF]
QED

Theorem after_nil:
  after (s:'st, []) = Idle s ∧ after (s, h::t) = Out s (h::t)
Proof
  simp[after_def]
QED

Theorem vat_of_vat_tree:
  vat_tree (vat_of step (s:'st) : 'r vtree)
Proof
  irule vat_tree_coind >>
  qexists_tac `λt. ∃s os. t = itree_unfold (mnext step) (after (s, os))` >>
  conj_tac
  >- (simp[vat_of_def] >> qexistsl_tac [`s`,`[]`] >> simp[after_nil]) >>
  simp[] >> rpt strip_tac >>
  Cases_on `os` >> simp[after_nil]
  >- (
    ntac 3 disj2_tac >> simp[unfold_idle] >> rpt strip_tac
    >- metis_tac[pairTheory.PAIR] >>
    simp[unfold_rcv] >> simp[unfold_put]) >>
  ntac 2 disj2_tac >> disj1_tac >> simp[unfold_out] >> metis_tac[]
QED

(* the turn function folded over a list of records *)
Definition mfold_def:
  mfold step (s:'st) [] = (s, []:word8 list list) ∧
  mfold step s (r::rs) =
    let (s1,o1) = step s r; (s2,o2) = mfold step s1 rs in (s2, o1 ++ o2)
End

Theorem mrun_after[local]:
  ∀os s. mrun (itree_unfold (mnext step) (after (s:'st, os)) : 'r vtree) [] os
           (itree_unfold (mnext step) (Idle s))
Proof
  Induct >> rw[after_nil]
  >- simp[Once mrun_cases] >>
  simp[unfold_out] >> simp[Once mrun_cases]
QED

Theorem mrun_idle_step[local]:
  HD r = 1w ∧
  mrun (itree_unfold (mnext step) (after (step (s:'st) r)) : 'r vtree) J g t ⇒
  mrun (itree_unfold (mnext step) (Idle s)) (r::J) g t
Proof
  strip_tac >> once_rewrite_tac[unfold_idle] >>
  simp[Once mrun_cases]
QED

Theorem mrun_idle[local]:
  ∀rs s s2 os.
    EVERY (λr. HD r = 1w) rs ∧ mfold step (s:'st) rs = (s2, os) ⇒
    mrun (itree_unfold (mnext step) (Idle s) : 'r vtree) rs os
      (itree_unfold (mnext step) (Idle s2))
Proof
  Induct
  >- (simp[mfold_def] >> simp[Once mrun_cases]) >>
  rpt gen_tac >> simp[mfold_def] >>
  rpt (pairarg_tac >> simp[]) >> strip_tac >> gvs[] >>
  irule mrun_idle_step >> simp[] >>
  `mrun (itree_unfold (mnext step) (after (s1,o1)) : 'r vtree) ([] ++ rs)
     (o1 ++ o2) (itree_unfold (mnext step) (Idle s2))` suffices_by simp[] >>
  irule mrun_trans >>
  qexists_tac `itree_unfold (mnext step) (Idle s1)` >>
  simp[mrun_after]
QED

Theorem mrun_vat_of:
  ∀rs s s2 os.
    EVERY (λr. HD r = 1w) rs ∧ mfold step (s:'st) rs = (s2, os) ⇒
    mrun (vat_of step s : 'r vtree) rs os (vat_of step s2)
Proof
  rw[vat_of_def] >> irule mrun_idle >> simp[]
QED
