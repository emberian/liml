(*
  The journal-replay relation, derived from the journaling discipline.

  vrep t as bs j relates two answer lists for one tree t:
    as  a run in which every input was either read from the journal (a jget
        reply with tag 1) or taken live and then journalled with jput;
    bs  the run in which every one of those inputs is read from the journal;
    j   the journal after the run as: the records read and the records
        written, in order of occurrence.

  vrep_sound: on a vat_tree the two runs end in the same subtree, both are
  well-formed paths, bs reads exactly j, asks no jput, and asks the same emit
  questions as the live run.
  vrep_total: every well-formed path of a vat_tree is such a run, followed by
  at most two more answers; those are there exactly when the run was stopped
  between receiving a live input and journalling it.
*)
Theory vatReplay
Ancestors
  itree itreeResidual ffi words vatShim vatNode
Libs
  preamble

Inductive vrep:
  (∀t. vrep (t:'r vtree) ([]:(ffi_outcome + word8 list) list)
          ([]:(ffi_outcome + word8 list) list) []) ∧
  (∀out k as bs j.
     vrep (k (INR [])) as bs j ⇒
     vrep (Vis (ExtCall «emit», out, []) k : 'r vtree)
       (INR [] :: as) (INR [] :: bs) j) ∧
  (* the live run itself read a journal record *)
  (∀b k q as bs j.
     LENGTH q = 63 ∧ vrep (k (INR (1w::q))) as bs j ⇒
     vrep (Vis (ExtCall «jget», [], b) k : 'r vtree)
       (INR (1w::q) :: as) (INR (1w::q) :: bs) ((1w::q) :: j)) ∧
  (* a live input, journalled *)
  (∀b k r0 x q as bs j.
     LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧ LENGTH q = 63 ∧
     vrep (k (INR (1w::q))) as bs j ⇒
     vrep (Vis (ExtCall «jget», [], b) k : 'r vtree)
       (INR r0 :: INR (x::q) :: INR [] :: as) (INR (1w::q) :: bs)
       ((1w::q) :: j))
End

(* the outputs handed to emit along a run *)
Definition emits_def:
  emits t as =
    MAP (λe. FST (SND e)) (FILTER (λe. FST e = ExtCall «emit») (asked t as))
End

(* the journal a run leaves behind: every record it read from the journal
   (a jget reply with tag 1) and every record it handed to jput, in order *)
Definition journal_of_def:
  journal_of t [] = [] ∧
  journal_of (Vis e k) (a::as) =
    (if FST e = ExtCall «jput» then [FST (SND e)]
     else if FST e = ExtCall «jget» then
       (case a of
        | INL _ => []
        | INR (r:word8 list) => if r ≠ [] ∧ HD r = 1w then [r] else [])
     else []) ++ journal_of (k a) as ∧
  journal_of (Ret r) (a::as) = [] ∧
  journal_of Div (a::as) = []
End

Theorem vat_tree_jget:
  vat_tree (Vis (ExtCall «jget», [], b) k : 'r vtree) ⇒
  LENGTH b = 64 ∧ ∀q. LENGTH q = 63 ⇒ vat_tree (k (INR (1w::q)))
Proof
  simp[Once vat_tree_cases]
QED

Theorem vat_tree_emit:
  vat_tree (Vis (ExtCall «emit», out, []) k : 'r vtree) ⇒
  vat_tree (k (INR []))
Proof
  simp[Once vat_tree_cases]
QED

Theorem vrep_sound:
  ∀t as bs j.
    vrep t as bs j ⇒
    vat_tree (t:'r vtree) ⇒
    follow t as = follow t bs ∧ fits t as ∧ fits t bs ∧
    journal_of t as = j ∧
    journal_read t bs = MAP INR j ∧
    journal_written t bs = [] ∧
    emits t as = emits t bs
Proof
  ho_match_mp_tac vrep_ind >> rpt conj_tac
  >- simp[follow_def, fits_def, asked_def, journal_of_def, journal_read_def,
          journal_written_def, emits_def]
  >- (
    rpt gen_tac >> strip_tac >> strip_tac >>
    drule vat_tree_emit >> strip_tac >>
    gvs[follow_def, fits_def, asked_def, journal_of_def, journal_read_def,
        journal_written_def, emits_def])
  >- (
    rpt gen_tac >> strip_tac >> strip_tac >>
    drule vat_tree_jget >> strip_tac >>
    gvs[follow_def, fits_def, asked_def, journal_of_def, journal_read_def,
        journal_written_def, emits_def])
  >- (
    rpt gen_tac >> strip_tac >> strip_tac >>
    drule vat_tree_jget >> strip_tac >>
    drule_all vat_jget_live >> strip_tac >>
    first_x_assum (qspecl_then [`x`,`q`] mp_tac) >> simp[] >> strip_tac >>
    gvs[follow_def, fits_def, asked_def, journal_of_def, journal_read_def,
        journal_written_def, emits_def])
QED

(* both runs consist of replies only *)
Theorem EVERY_ISR_MAP_INR[local]:
  ∀l. EVERY ISR l ⇒ ∃r. l = MAP INR r
Proof
  Induct >> rw[] >> gvs[] >> Cases_on `h` >> gvs[] >>
  rename1 `INR y::MAP INR r` >> qexists_tac `y::r` >> simp[]
QED

Theorem vrep_ISR[local]:
  ∀t as bs j. vrep (t:'r vtree) as bs j ⇒ EVERY ISR as ∧ EVERY ISR bs
Proof
  ho_match_mp_tac vrep_ind >> simp[]
QED

Theorem vrep_INR:
  vrep (t:'r vtree) as bs j ⇒ ∃ra rb. as = MAP INR ra ∧ bs = MAP INR rb
Proof
  strip_tac >> drule vrep_ISR >> metis_tac[EVERY_ISR_MAP_INR]
QED

Theorem vrep_replies:
  vrep (t:'r vtree) as bs j ⇒ ∃rb. bs = MAP INR rb
Proof
  metis_tac[vrep_INR]
QED

(* where a path that is not a whole number of turns stops: at a jget whose
   reply said "journal exhausted", before or after the live input arrived,
   and before that input was journalled *)
Definition stopped_def:
  stopped (t:'r vtree) (as2:(ffi_outcome + word8 list) list) ⇔
    as2 = [] ∨
    ∃b k r0.
      t = Vis (ExtCall «jget», [], b) k ∧ LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧
      (as2 = [INR r0] ∨
       ∃x q. LENGTH q = 63 ∧ as2 = [INR r0; INR (x::q)])
End

Theorem stopped_LENGTH:
  stopped (t:'r vtree) as2 ⇒ LENGTH as2 ≤ 2
Proof
  rw[stopped_def] >> simp[]
QED

Theorem vrep_total_lemma[local]:
  ∀n as t.
    LENGTH as ≤ n ∧ vat_tree (t:'r vtree) ∧ fits t as ⇒
    ∃as1 as2 bs j t'.
      as = as1 ++ as2 ∧ vrep t as1 bs j ∧
      follow t as1 = SOME t' ∧ stopped t' as2
Proof
  Induct
  >- (rw[] >> simp[follow_def, stopped_def] >> metis_tac[vrep_rules]) >>
  rpt strip_tac >>
  Cases_on `as`
  >- (qexistsl_tac [`[]`,`[]`,`[]`,`[]`] >>
      simp[vrep_rules, follow_def, stopped_def]) >>
  rename1 `fits t (a::rest)` >>
  qpat_assum `vat_tree _`
    (strip_assume_tac o SRULE [Once vat_tree_cases]) >>
  gvs[fits_def] >>
  Cases_on `a` >> gvs[]
  >- ( (* emit *)
    first_x_assum (qspecl_then [`rest`,`k (INR [])`] mp_tac) >>
    simp[] >> strip_tac >> gvs[] >>
    qexistsl_tac [`INR []::as1`,`as2`,`INR []::bs`,`j`] >>
    simp[follow_def] >> irule (cj 2 vrep_rules) >> simp[]) >>
  rename1 `k (INR r)` >>
  Cases_on `HD r = 1w`
  >- ( (* a journal record *)
    Cases_on `r` >> gvs[] >> rename1 `k (INR (1w::q))` >>
    first_x_assum (qspecl_then [`rest`,`k (INR (1w::q))`] mp_tac) >>
    simp[] >> strip_tac >> gvs[] >>
    qexistsl_tac [`INR (1w::q)::as1`,`as2`,`INR (1w::q)::bs`,`(1w::q)::j`] >>
    simp[follow_def] >> irule (cj 3 vrep_rules) >> simp[]) >>
  (* journal exhausted *)
  drule vat_jget_live >> disch_then (qspec_then `r` mp_tac) >> simp[] >>
  strip_tac >>
  Cases_on `rest`
  >- (qexistsl_tac [`[]`,`[INR r]`,`[]`,`[]`] >>
      simp[vrep_rules, follow_def, stopped_def]) >>
  rename1 `fits _ (a2::rest2)` >>
  gvs[fits_def] >> Cases_on `a2` >> gvs[] >>
  rename1 `k2 (INR y)` >> Cases_on `y` >> gvs[] >>
  rename1 `k2 (INR (x::q))` >>
  first_x_assum (qspecl_then [`x`,`q`] mp_tac) >> simp[] >> strip_tac >>
  Cases_on `rest2`
  >- (qexistsl_tac [`[]`,`[INR r; INR (x::q)]`,`[]`,`[]`] >>
      simp[vrep_rules, follow_def, stopped_def]) >>
  rename1 `fits _ (a3::rest3)` >>
  gvs[fits_def] >> Cases_on `a3` >> gvs[] >>
  first_x_assum (qspecl_then [`rest3`,`k (INR (1w::q))`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  qexistsl_tac [`INR r::INR (x::q)::INR []::as1`,`as2`,
                `INR (1w::q)::bs`,`(1w::q)::j`] >>
  simp[follow_def] >> irule (cj 4 vrep_rules) >> simp[]
QED

Theorem vrep_total:
  vat_tree (t:'r vtree) ∧ fits t as ⇒
  ∃as1 as2 bs j t'.
    as = as1 ++ as2 ∧ vrep t as1 bs j ∧ LENGTH as2 ≤ 2 ∧
    follow t as1 = SOME t' ∧ stopped t' as2
Proof
  strip_tac >>
  qspecl_then [`LENGTH as`,`as`,`t`] mp_tac vrep_total_lemma >>
  simp[] >> strip_tac >> imp_res_tac stopped_LENGTH >> metis_tac[]
QED
