(*
  What it is for a tree to be the vat hosting a pure turn function.

    host_tree turn st xs t   t is the journaling vat whose resident is the
                             function `turn`, in state st, with the messages
                             xs still to be emitted before the next input.

  It is stated on interaction trees only.  Any such tree follows the
  journaling discipline (vat_tree), and the sequential machine mrun of
  vatNode run on it is `turn` folded over the journal: its output on the
  records J is a prefix of the pending messages followed by run_outs, and
  the whole of that output is reached.
*)
Theory vatHostTree
Ancestors
  itree itreeResidual ffi words mlstring vatNode
Libs
  preamble

(* the bytes handed to emit for a message *)
Definition str_bytes_def:
  str_bytes (s:mlstring) = MAP (λc. n2w (ORD c)) (explode s) : word8 list
End

(* a 64-byte record as the string the turn function is given *)
Definition rec_str_def:
  rec_str (r:word8 list) = implode (MAP (CHR o w2n) r)
End

Definition run_outs_def:
  run_outs turn st [] = [] ∧
  run_outs turn st (r::J) =
    MAP str_bytes (SND (turn st (rec_str r))) ++
    run_outs turn (FST (turn st (rec_str r))) J
End

Definition run_state_def:
  run_state turn st [] = st ∧
  run_state turn st (r::J) = run_state turn (FST (turn st (rec_str r))) J
End

CoInductive host_tree:
  (∀turn st x xs k.
     host_tree turn st xs (k (INR [])) ⇒
     host_tree turn st (x::xs)
       (Vis (ExtCall «emit», str_bytes x, []) k : 'r vtree)) ∧
  (∀turn st b k.
     LENGTH b = 64 ∧
     (∀q. LENGTH q = 63 ⇒
          host_tree turn (FST (turn st (rec_str (1w::q))))
            (SND (turn st (rec_str (1w::q)))) (k (INR (1w::q)))) ∧
     (∀r0 x q.
        LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧ LENGTH q = 63 ⇒
        ∃k2 k3.
          k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
          k2 (INR (x::q)) = Vis (ExtCall «jput», 1w::q, []) k3 ∧
          k3 (INR []) = k (INR (1w::q))) ⇒
     host_tree turn st [] (Vis (ExtCall «jget», [], b) k : 'r vtree))
End

Theorem host_tree_vat_tree:
  host_tree turn st xs (t:'r vtree) ⇒ vat_tree t
Proof
  strip_tac >> irule vat_tree_coind >>
  qexists_tac `λt. ∃st xs. host_tree turn st xs t` >>
  conj_tac >- (simp[] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >>
  pop_assum (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
  metis_tac[]
QED

(* M's output is a prefix of the fold *)
Theorem host_tree_mrun_prefix:
  ∀t J g t'. mrun t J g t' ⇒
    ∀st xs. host_tree turn st xs (t:'r vtree) ∧ EVERY rec_ok J ⇒
            g ≼ MAP str_bytes xs ++ run_outs turn st J
Proof
  ho_match_mp_tac mrun_ind >> rw[]
  >- (qpat_x_assum `host_tree _ _ _ _`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      first_x_assum irule >> simp[])
  >- (qpat_x_assum `host_tree _ _ _ _`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      drule rec_ok_cons >> strip_tac >> gvs[run_outs_def] >>
      first_x_assum irule >> simp[])
QED

(* and the whole fold is reached, at a tree that is the vat in the folded
   state with nothing pending *)
Theorem host_tree_mrun_complete:
  ∀J st xs t.
    host_tree turn st xs (t:'r vtree) ∧ EVERY rec_ok J ⇒
    ∃t'. mrun t J (MAP str_bytes xs ++ run_outs turn st J) t' ∧
         host_tree turn (run_state turn st J) [] t'
Proof
  Induct
  >- (simp[run_outs_def, run_state_def] >> gen_tac >> Induct >> rw[]
      >- (qexists_tac `t` >> simp[Once mrun_cases]) >>
      qpat_x_assum `host_tree _ _ _ _`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      first_x_assum drule >> strip_tac >>
      simp[Once mrun_cases] >> metis_tac[]) >>
  gen_tac >> gen_tac >> Induct >> rw[]
  >- (qpat_x_assum `host_tree _ _ _ _`
        (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
      drule rec_ok_cons >> strip_tac >> gvs[run_outs_def, run_state_def] >>
      first_x_assum drule >> strip_tac >>
      simp[Once mrun_cases] >> metis_tac[]) >>
  qpat_x_assum `host_tree _ _ _ _`
    (strip_assume_tac o SRULE [Once host_tree_cases]) >> gvs[] >>
  first_x_assum (qspec_then `k (INR [])` mp_tac) >> simp[] >> strip_tac >>
  simp[Once mrun_cases] >> metis_tac[]
QED
