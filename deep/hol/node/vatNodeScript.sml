(*
  T3, one node: a journaling vat with crashes refines one sequential machine.

  Everything is stated on interaction trees over the vat calls
  jget / recv / jput / emit, with no reference to how the tree was produced.

    vat_tree t   t follows the journaling discipline: at every input point a
                 live input is journalled before the program continues, and
                 continuing after the journalled record r is the same tree as
                 reading r back from the journal.
    nstep t0     the node: it runs the tree against a durable journal with a
                 cursor, takes live inputs when the journal is exhausted, and
                 may crash at any step, restarting the tree from its root
                 with the journal kept.
    mrun t J g   the sequential machine M: no journal, no crash; it is handed
                 the records J one by one and emits g.

  crash_refinement: whatever the node did, with however many crashes, the
  output of each of its incarnations is an output of M on a prefix of the
  final journal.  mrun_chain: those outputs are all prefixes of one
  sequence, so a sink that keeps the longest prefix sees exactly M.
*)
Theory vatNode
Ancestors
  itree itreeResidual ffi words
Libs
  preamble

Type vtree = “:(ffi_outcome + word8 list,
               ffiname # word8 list # word8 list, 'r) itree”

CoInductive vat_tree:
  vat_tree (Div:'r vtree) ∧
  (∀r. vat_tree (Ret r : 'r vtree)) ∧
  (∀out k.
     vat_tree (k (INR [])) ⇒
     vat_tree (Vis (ExtCall «emit», out, []) k : 'r vtree)) ∧
  (∀b k.
     LENGTH b = 64 ∧
     (∀q. LENGTH q = 63 ⇒ vat_tree (k (INR (1w::q)))) ∧
     (∀r0 x q.
        LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧ LENGTH q = 63 ⇒
        ∃k2 k3.
          k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
          k2 (INR (x::q)) = Vis (ExtCall «jput», 1w::q, []) k3 ∧
          k3 (INR []) = k (INR (1w::q))) ⇒
     vat_tree (Vis (ExtCall «jget», [], b) k : 'r vtree))
End

(* ---------- the sequential machine ---------- *)

Inductive mrun:
  (∀t. mrun (t:'r vtree) [] [] t) ∧
  (∀out k J g t'.
     mrun (k (INR [])) J g t' ⇒
     mrun (Vis (ExtCall «emit», out, []) k : 'r vtree) J (out::g) t') ∧
  (∀c b k r J g t'.
     mrun (k (INR r)) J g t' ⇒
     mrun (Vis (ExtCall «jget», c, b) k : 'r vtree) (r::J) g t')
End

Theorem mrun_emit_snoc:
  ∀t J g t'. mrun t J g t' ⇒
    ∀out k. t' = Vis (ExtCall «emit», out, []) k ⇒
            mrun (t:'r vtree) J (g ++ [out]) (k (INR []))
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  simp[Once mrun_cases] >> simp[Once mrun_cases]
QED

Theorem mrun_jget_snoc:
  ∀t J g t'. mrun t J g t' ⇒
    ∀c b k r. t' = Vis (ExtCall «jget», c, b) k ⇒
              mrun (t:'r vtree) (J ++ [r]) g (k (INR r))
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  simp[Once mrun_cases] >> simp[Once mrun_cases]
QED

(* M is deterministic: its outputs on comparable journals are comparable *)
Theorem mrun_chain:
  ∀t J1 g1 t1. mrun t J1 g1 t1 ⇒
    ∀J2 g2 t2. mrun (t:'r vtree) J2 g2 t2 ∧ J1 ≼ J2 ⇒
               g1 ≼ g2 ∨ (J1 = J2 ∧ g2 ≼ g1)
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  qpat_x_assum `mrun (Vis _ _) _ _ _` mp_tac >>
  simp[Once mrun_cases] >> rw[] >> gvs[] >>
  first_x_assum drule >> rw[] >> gvs[]
QED

(* ---------- the node ---------- *)

Datatype:
  node = <| pos     : 'r vtree ;
            journal : word8 list list ;
            cursor  : num ;
            seg     : word8 list list ;       (* emitted by this incarnation *)
            past    : word8 list list list |> (* emitted by earlier ones *)
End

Inductive nstep:
  (* jget: the next journal record *)
  (∀t0 s c b k.
     s.pos = Vis (ExtCall «jget», c, b) k ∧ s.cursor < LENGTH s.journal ⇒
     nstep (t0:'r vtree) s
       (s with <| pos := k (INR (EL s.cursor s.journal));
                  cursor := s.cursor + 1 |>)) ∧
  (* jget: journal exhausted, any reply without the record tag *)
  (∀t0 s c b k r0.
     s.pos = Vis (ExtCall «jget», c, b) k ∧ ¬(s.cursor < LENGTH s.journal) ∧
     LENGTH r0 = LENGTH b ∧ HD r0 ≠ 1w ⇒
     nstep (t0:'r vtree) s (s with pos := k (INR r0))) ∧
  (* recv: any live input *)
  (∀t0 s c b k x.
     s.pos = Vis (ExtCall «recv», c, b) k ∧ LENGTH x = LENGTH b ⇒
     nstep (t0:'r vtree) s (s with pos := k (INR x))) ∧
  (* jput: append durably; the cursor is left after the new record *)
  (∀t0 s rcd k.
     s.pos = Vis (ExtCall «jput», rcd, []) k ⇒
     nstep (t0:'r vtree) s
       (s with <| pos := k (INR []); journal := s.journal ++ [rcd];
                  cursor := LENGTH s.journal + 1 |>)) ∧
  (* emit: an external effect *)
  (∀t0 s out k.
     s.pos = Vis (ExtCall «emit», out, []) k ⇒
     nstep (t0:'r vtree) s
       (s with <| pos := k (INR []); seg := s.seg ++ [out] |>)) ∧
  (* crash: everything but the journal and the outside world is lost *)
  (∀t0 s.
     nstep (t0:'r vtree) s
       (s with <| pos := t0; cursor := 0; seg := []; past := s.seg :: s.past |>))
End

Definition node_init_def:
  node_init (t0:'r vtree) =
    <| pos := t0; journal := []; cursor := 0; seg := []; past := [] |>
End

Definition rec_ok_def:
  rec_ok (r:word8 list) ⇔ LENGTH r = 64 ∧ HD r = 1w
End

(* g is an output of M on some prefix of the journal J *)
Definition m_output_def:
  m_output (t0:'r vtree) J g ⇔
    ∃n t'. n ≤ LENGTH J ∧ mrun t0 (TAKE n J) g t'
End

Definition node_inv_def:
  node_inv (t0:'r vtree) s ⇔
    EVERY rec_ok s.journal ∧
    EVERY (m_output t0 s.journal) s.past ∧
    ((s.cursor ≤ LENGTH s.journal ∧
      mrun t0 (TAKE s.cursor s.journal) s.seg s.pos ∧ vat_tree s.pos) ∨
     (∃b k r0.
        s.cursor = LENGTH s.journal ∧
        mrun t0 s.journal s.seg (Vis (ExtCall «jget», [], b) k) ∧
        vat_tree (Vis (ExtCall «jget», [], b) k : 'r vtree) ∧
        LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧
        (s.pos = k (INR r0) ∨
         ∃k2 x q. k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
                  LENGTH q = 63 ∧ s.pos = k2 (INR (x::q)))))
End

Theorem m_output_snoc:
  m_output t0 J g ⇒ m_output (t0:'r vtree) (J ++ [r]) g
Proof
  rw[m_output_def] >> qexists_tac `n` >> simp[TAKE_APPEND1] >>
  metis_tac[]
QED

Theorem node_inv_seg:
  node_inv t0 s ⇒ m_output (t0:'r vtree) s.journal s.seg
Proof
  rw[node_inv_def, m_output_def]
  >- (qexists_tac `s.cursor` >> simp[] >> metis_tac[]) >>
  qexists_tac `LENGTH s.journal` >> simp[] >> metis_tac[]
QED

Theorem rec_ok_cons:
  rec_ok r ⇒ ∃q. r = 1w::q ∧ LENGTH q = 63
Proof
  Cases_on `r` >> rw[rec_ok_def]
QED

Theorem vat_jget_live:
  vat_tree (Vis (ExtCall «jget», [], b) k : 'r vtree) ∧
  LENGTH r0 = 64 ∧ HD r0 ≠ 1w ⇒
  ∃k2. k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
       ∀x q. LENGTH q = 63 ⇒
         ∃k3. k2 (INR (x::q)) = Vis (ExtCall «jput», 1w::q, []) k3 ∧
              k3 (INR []) = k (INR (1w::q)) ∧
              vat_tree (k (INR (1w::q)))
Proof
  simp[Once vat_tree_cases] >> strip_tac >>
  `∃k2 k3. k (INR r0) = Vis (ExtCall «recv»,[],r0) k2 ∧
           k2 (INR (ARB::REPLICATE 63 0w)) =
             Vis (ExtCall «jput»,1w::REPLICATE 63 0w,[]) k3 ∧
           k3 (INR []) = k (INR (1w::REPLICATE 63 0w))` by
    (first_assum irule >> simp[]) >>
  qexists_tac `k2` >> simp[] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`r0`,`x`,`q`] mp_tac) >> simp[] >>
  strip_tac >> gvs[]
QED

Theorem node_inv_step:
  vat_tree t0 ∧ node_inv t0 s ∧ nstep (t0:'r vtree) s s' ⇒ node_inv t0 s'
Proof
  strip_tac >> drule node_inv_seg >> strip_tac >>
  Cases_on `s' = s with <|pos := t0; cursor := 0; seg := [];
                          past := s.seg::s.past|>`
  >- (gvs[node_inv_def] >> simp[Once mrun_cases]) >>
  qpat_x_assum `node_inv _ _` (strip_assume_tac o SRULE [node_inv_def])
  >- ( (* replaying, or running a turn *)
    qpat_assum `vat_tree s.pos`
      (strip_assume_tac o SIMP_RULE (srw_ss()) [Once vat_tree_cases]) >>
    qpat_x_assum `nstep _ _ _` mp_tac >>
    simp[Once nstep_cases] >> strip_tac >> gvs[]
    >- (simp[node_inv_def] >> disj1_tac >> drule mrun_emit_snoc >> simp[])
    >- (
      `rec_ok (EL s.cursor s.journal)` by gvs[EVERY_EL] >>
      drule rec_ok_cons >> strip_tac >>
      simp[node_inv_def] >> disj1_tac >> simp[TAKE_EL_SNOC, SNOC_APPEND] >>
      drule mrun_jget_snoc >> simp[])
    >- (
      `s.cursor = LENGTH s.journal` by decide_tac >>
      simp[node_inv_def] >> disj2_tac >>
      qexistsl_tac [`b`,`k`,`r0`] >> gvs[TAKE_LENGTH_ID]))
  >- ( (* journal exhausted: waiting for a live input *)
    drule_all vat_jget_live >> strip_tac >>
    qpat_x_assum `nstep _ _ _` mp_tac >>
    simp[Once nstep_cases] >> strip_tac >> gvs[] >>
    Cases_on `x` >> gvs[] >>
    simp[node_inv_def] >> disj2_tac >>
    qexistsl_tac [`b`,`k`,`r0`] >> simp[] >> disj2_tac >>
    qexistsl_tac [`h`,`t`] >> gvs[])
  >- ( (* live input received, not yet journalled *)
    drule_all vat_jget_live >> strip_tac >> gvs[] >>
    first_x_assum (qspecl_then [`x`,`q`] mp_tac) >> simp[] >> strip_tac >>
    qpat_x_assum `nstep _ _ _` mp_tac >>
    simp[Once nstep_cases] >> strip_tac >> gvs[] >>
    simp[node_inv_def, rec_ok_def] >> conj_tac
    >- (irule EVERY_MONOTONIC >> goal_assum $ drule_at Any >>
        simp[m_output_snoc]) >>
    disj1_tac >> simp[TAKE_LENGTH_TOO_LONG] >>
    drule mrun_jget_snoc >> simp[])
QED

Theorem node_inv_rtc:
  ∀s0 s. (nstep (t0:'r vtree))^* s0 s ⇒
         vat_tree t0 ∧ node_inv t0 s0 ⇒ node_inv t0 s
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[] >> metis_tac[node_inv_step]
QED

Theorem crash_refinement:
  vat_tree t0 ∧ (nstep t0)^* (node_init (t0:'r vtree)) s ⇒
  EVERY rec_ok s.journal ∧
  m_output t0 s.journal s.seg ∧
  EVERY (m_output t0 s.journal) s.past
Proof
  strip_tac >> drule node_inv_rtc >>
  impl_tac
  >- (simp[node_inv_def, node_init_def] >> simp[Once mrun_cases]) >>
  strip_tac >> imp_res_tac node_inv_seg >> gvs[node_inv_def]
QED
