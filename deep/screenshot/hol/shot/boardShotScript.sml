(*
  The capture and restore theorems for the program that runs.

  The interface of deep/screenshot/board is a system of vats in the sense of
  vatSys in which every vat runs the one CakeML program board_prog (its role
  comes from the first message it consumes).  Everything here is an instance
  of a theorem about arbitrary vats; what makes the instance possible is
  board_prog_vat_tree, the theorem that the CakeML program follows the
  journaling discipline, and board_prog_run, that its output is the turn
  function folded over its journal.
*)
Theory boardShot
Ancestors
  itree itreeResidual ffi words itree_semantics vatNode vatSys vatCut
  vatLive boardTurn boardProg
Libs
  preamble

Definition board_roots_def:
  board_roots = (λv:word8. itree_semantics board_prog)
End

Theorem board_roots_vat_tree:
  ∀v. vat_tree (board_roots v)
Proof
  simp[board_roots_def, board_prog_vat_tree]
QED

Theorem recs_ok:
  ∀ids. EVERY rec_ok (recs out ids)
Proof
  Induct >> simp[recs_def] >> Cases >> simp[rec_of_ok] >> gvs[recs_def]
QED

(* Live restore of a capture taken while the interface runs. *)
Theorem board_live_restore:
  reach board_roots s ∧ sub J G s ∧ local board_roots J G ∧ consistent J G ∧
  is_restore board_roots J G r ⇒
  reach board_roots r ∧ msteps r s
Proof
  metis_tac[cut_reachable]
QED

(* A capture whose pieces do not fit restores to no state of the interface. *)
Theorem board_torn_restore:
  is_restore board_roots J G r ∧ ¬consistent J G ⇒ ¬reach board_roots r
Proof
  metis_tac[cut_inconsistent]
QED

(* The capture of a whole state restores to that state and no other. *)
Theorem board_whole_restore:
  reach board_roots s ∧ is_restore board_roots s.hist s.out r ⇒ r = s
Proof
  metis_tac[reach_minv, capture_restore, is_restore_unique]
QED

(* What each vat of a reachable state has emitted is the turn function
   folded over the records it has consumed, cut off where the vat stands. *)
Theorem board_emits_fold:
  reach board_roots s ∧ v ≠ usr ⇒
  s.out v ≼ board_run board_s0 (recs s.out (s.hist v))
Proof
  strip_tac >> drule reach_minv >> strip_tac >>
  `mrun (itree_semantics board_prog) (recs s.out (s.hist v)) (s.out v) (s.pos v)` by
    (gvs[minv_def, board_roots_def]) >>
  metis_tac[board_prog_run_prefix, recs_ok]
QED
