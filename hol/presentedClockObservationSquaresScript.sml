Theory presentedClockObservationSquares
Ancestors presentedClockObservation list pair

Definition pcs_turn_def:
  pcs_turn (b,g:num) = (~b,g)
End
Definition pcs_inverse_def:
  pcs_inverse w = REVERSE (MAP pcs_turn w)
End
Theorem pcs_inverse_legal:
  !w. pco_legal ns (pcs_inverse w) <=> pco_legal ns w
Proof
  `!s. SND (pcs_turn s) = SND s` by (PairCases >> simp[pcs_turn_def]) >>
  simp[pcs_inverse_def,pco_legal_def,EVERY_MAP]
QED
Triviality pcs_cancel_letter:
  pco_wf ps ns f g rs /\ MEM (SND s) ns /\ MEM x ps ==>
  pco_letter f g (pcs_turn s) (pco_letter f g s x) = x
Proof Cases_on `s` >> simp[pcs_turn_def,pco_letter_def,pco_wf_def] >> rw[] >> metis_tac[]
QED
Theorem pcs_cancel:
  pco_wf ps ns f g rs ==>
  !w x. pco_legal ns w /\ MEM x ps ==>
    pco_word f g (pcs_inverse w) (pco_word f g w x) = x
Proof
  strip_tac >> Induct >- simp[pcs_inverse_def,pco_word_def] >>
  rpt gen_tac >> simp[pcs_inverse_def,pco_word_def,pco_word_append,pco_legal_def] >>
  strip_tac >>
  `pco_word f g (pcs_inverse w) (pco_word f g w (pco_letter f g h x)) = pco_letter f g h x`
    by metis_tac[pco_letter_member,pco_legal_def] >> fs[pcs_inverse_def] >>
  metis_tac[pcs_cancel_letter]
QED
Definition pcs_image_def:
  pcs_image phi (forward,g:num) = if forward then phi g else pcs_inverse (phi g)
End
Definition pcs_sub_def:
  pcs_sub phi word = FLAT (MAP (pcs_image phi) word)
End
Triviality pcs_sub_cons:
  pcs_sub phi (s::w) = pcs_image phi s ++ pcs_sub phi w
Proof simp[pcs_sub_def]
QED
Triviality pcs_word_legal_cons:
  pco_legal ns (s::w) <=> MEM (SND s) ns /\ pco_legal ns w
Proof simp[pco_legal_def]
QED
Definition pcs_positive_def:
  pcs_positive ps ns f phi j u v R <=>
    !letter x. MEM letter ns /\ MEM x ps ==>
      R (j (f letter x)) (pco_word u v (phi letter) (j x))
End
Definition pcs_all_def:
  pcs_all ps ns f g phi j u v R <=>
    !word x. pco_legal ns word /\ MEM x ps ==>
      R (j (pco_word f g word x)) (pco_word u v (pcs_sub phi word) (j x))
End
Definition pcs_model_def:
  pcs_model R nt u v <=>
   (!x. R x x) /\ (!x y. R x y ==> R y x) /\ (!x y z. R x y /\ R y z ==> R x z) /\
   (!w x y. pco_legal nt w /\ R x y ==> R (pco_word u v w x) (pco_word u v w y))
End
Theorem pcs_physical_model:
  pcs_model (=) nt u v
Proof simp[pcs_model_def]
QED
Theorem pcs_quotient_model:
  pcs_model (pco_related qs nt u v rt) nt u v
Proof simp[pcs_model_def] >> metis_tac[pco_equivalence,pco_stable]
QED
Definition pcs_port_data_def:
  pcs_port_data ps ns f g rs qs nt u v rt phi j <=>
    pco_wf ps ns f g rs /\ pco_wf qs nt u v rt /\
    (!x. MEM x ps ==> MEM (j x) qs) /\ (!l. MEM l ns ==> pco_legal nt (phi l))
End
Theorem pcs_image_legal:
  (!l. MEM l ns ==> pco_legal nt (phi l)) ==>
    (!s. MEM (SND s) ns ==> pco_legal nt (pcs_image phi s)) /\
    (!w. pco_legal ns w ==> pco_legal nt (pcs_sub phi w))
Proof
  strip_tac >>
  `!s. MEM (SND s) ns ==> pco_legal nt (pcs_image phi s)` by
    (PairCases >> simp[pcs_image_def] >> rw[] >> simp[pcs_inverse_legal]) >>
  conj_tac >- simp[] >> Induct >> simp[pcs_sub_def,pco_legal_def] >> fs[pco_legal_def] >> metis_tac[pcs_sub_def]
QED
Theorem pcs_negative:
  pcs_port_data ps ns f g rs qs nt u v rt phi j /\ pcs_model R nt u v /\
  pcs_positive ps ns f phi j u v R ==>
    !l x. MEM l ns /\ MEM x ps ==>
      R (j (g l x)) (pco_word u v (pcs_inverse (phi l)) (j x))
Proof
  rw[pcs_port_data_def,pcs_positive_def,pcs_model_def] >>
  `MEM (g l x) ps /\ f l (g l x) = x` by (fs[pco_wf_def] >> metis_tac[]) >>
  Q.SUBGOAL_THEN `R (j x) (pco_word u v (phi l) (j (g l x)))` assume_tac
    >- (qpat_assum `!letter x. MEM letter ns /\ MEM x ps ==> R _ _` (qspecl_then [`l`,`g l x`] mp_tac) >>
        impl_tac >- simp[] >> strip_tac >> metis_tac[]) >>
  Q.SUBGOAL_THEN `pco_word u v (pcs_inverse (phi l)) (pco_word u v (phi l) (j (g l x))) = j (g l x)` assume_tac
    >- (irule pcs_cancel >> qexistsl_tac [`nt`,`qs`,`rt`] >> simp[]) >>
  qpat_assum `!w x y. pco_legal _ _ /\ _ ==> _`
    (qspecl_then [`pcs_inverse (phi l)`,`j x`,`pco_word u v (phi l) (j (g l x))`] mp_tac) >>
  impl_tac >- simp[pcs_inverse_legal] >> strip_tac >> metis_tac[]
QED
Triviality pcs_sub_legal:
  (!l. MEM l ns ==> pco_legal nt (phi l)) ==>
  !w. pco_legal ns w ==> pco_legal nt (pcs_sub phi w)
Proof metis_tac[pcs_image_legal]
QED
Theorem pcs_signed:
  pcs_port_data ps ns f g rs qs nt u v rt phi j /\ pcs_model R nt u v /\
  pcs_positive ps ns f phi j u v R ==>
  !s x. MEM (SND s) ns /\ MEM x ps ==>
    R (j (pco_letter f g s x)) (pco_word u v (pcs_image phi s) (j x))
Proof strip_tac >> PairCases >> Cases_on `s0` >> simp[pco_letter_def,pcs_image_def] >>
  metis_tac[pcs_negative,pcs_positive_def]
QED
(* The runtime tests one forward square for each entry of the old roster.
   The observer may compare literal coordinates or receiving quotient
   classes. This single criterion covers every signed interpreted program. *)
Theorem pcs_positive_exact:
  pcs_port_data ps ns f g rs qs nt u v rt phi j /\ pcs_model R nt u v ==>
  (pcs_positive ps ns f phi j u v R <=> pcs_all ps ns f g phi j u v R)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `!s x. MEM (SND s) ns /\ MEM x ps ==> R (j (pco_letter f g s x)) (pco_word u v (pcs_image phi s) (j x))`
        by metis_tac[pcs_signed] >>
      `!w. pco_legal ns w ==> pco_legal nt (pcs_sub phi w)` by (fs[pcs_port_data_def] >> metis_tac[pcs_sub_legal]) >>
      simp[pcs_all_def] >> Induct
      >- (simp[pcs_sub_def,pco_word_def] >> metis_tac[pcs_model_def]) >>
      rpt gen_tac >> simp[pcs_word_legal_cons,pcs_sub_cons,pco_word_def,pco_word_append] >> strip_tac >>
      Q.SUBGOAL_THEN `MEM (pco_letter f g h x) ps` assume_tac >- metis_tac[pcs_port_data_def,pco_letter_member] >>
      Q.SUBGOAL_THEN `pco_legal nt (pcs_sub phi word)` assume_tac >- simp[] >>
      Q.SUBGOAL_THEN `R (j (pco_word f g word (pco_letter f g h x)))
         (pco_word u v (pcs_sub phi word) (j (pco_letter f g h x)))` assume_tac >- simp[] >>
      qpat_x_assum `pcs_model _ _ _ _` (strip_assume_tac o REWRITE_RULE[pcs_model_def]) >>
      qpat_assum `!x y z. R x y /\ R y z ==> _` irule >>
      qexists_tac `pco_word u v (pcs_sub phi word) (j (pco_letter f g h x))` >> simp[] >>
      qpat_assum `!w x y. pco_legal nt w /\ _ ==> _` irule >> simp[]) >>
  simp[pcs_all_def,pcs_positive_def] >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`[(T,letter)]`,`x`] mp_tac) >>
  simp[pco_legal_def,pco_word_def,pco_letter_def,pcs_sub_def,pcs_image_def]
QED

Theorem pcs_sub_append:
  pcs_sub phi (a ++ b) = pcs_sub phi a ++ pcs_sub phi b
Proof simp[pcs_sub_def,FLAT_APPEND]
QED
Triviality pcs_turn_turn:
  !s. pcs_turn (pcs_turn s) = s
Proof PairCases >> simp[pcs_turn_def]
QED
Theorem pcs_inverse_append:
  pcs_inverse (a ++ b) = pcs_inverse b ++ pcs_inverse a
Proof simp[pcs_inverse_def,REVERSE_APPEND]
QED
Theorem pcs_inverse_inverse:
  !w. pcs_inverse (pcs_inverse w) = w
Proof
  Induct >- simp[pcs_inverse_def] >>
  simp[pcs_inverse_def,MAP_REVERSE,MAP_MAP_o,combinTheory.o_DEF,pcs_turn_turn]
QED
Theorem pcs_sub_inverse:
  !w. pcs_sub phi (pcs_inverse w) = pcs_inverse (pcs_sub phi w)
Proof
  Induct >- simp[pcs_sub_def,pcs_inverse_def] >>
  PairCases >> Cases_on `h0` >>
  `!s w. pcs_inverse (s::w) = pcs_inverse w ++ [pcs_turn s]` by simp[pcs_inverse_def] >>
  simp[pcs_sub_cons,pcs_sub_append,pcs_turn_def,pcs_image_def,pcs_inverse_append,pcs_inverse_inverse] >>
  simp[pcs_sub_def]
QED
(* An interpreted word across two ports is literally the single composite
   word, including order, inverse directions, and repeated letters. *)
Theorem pcs_sub_compose:
  !w. pcs_sub psi (pcs_sub phi w) = pcs_sub (λl. pcs_sub psi (phi l)) w
Proof
  Induct >- simp[pcs_sub_def] >> PairCases >> Cases_on `h0` >>
  simp[pcs_sub_cons,pcs_sub_append,pcs_image_def,pcs_sub_inverse]
QED
