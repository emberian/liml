Theory holeForecastCompatibility
Ancestors holeFutureUniform holeFutureCertificate holeDonation holeProtocol
          residentCalculus requestTransport list

(* The first opcode-37 certificates could skip a true arm only when the
   pin/guard lookup returned SOME F. Keep that historical judgment here
   so the comparison applies to the exact same seed and choice words. *)
Definition hfc_old_tree_def:
  hfc_old_tree base goal choices i pins guards (HPLeaf h ds) =
    hfu_leaf base goal pins h ds /\
  hfc_old_tree base goal choices i pins guards (HPTest a b yes no) =
    ((if MEM (2*i+1) choices then hfu_guard pins guards a b = SOME F
      else hfc_old_tree base goal choices (2*i) (hfu_learn pins a b)
             ((T,a,b)::guards) yes) /\
     (if MEM (2*i) choices then hfu_guard pins guards a b = SOME T
      else hfc_old_tree base goal choices (2*i+1) pins ((F,a,b)::guards) no))
End

Definition hfc_old_check_def:
  hfc_old_check arity G env p slots base cert <=>
    arity <= LENGTH cert /\ LENGTH G = LENGTH env /\ rp_check_code G p /\
    let t = hp_compile G env p slots;
        goal = hd_residue base (hp_pack (hp_run (rq_env (TAKE arity cert)) t))
    in hfc_old_tree base goal (DROP arity cert) 1 [] [] t
End

Triviality hfc_old_false:
  hfu_guard pins guards a b = SOME F ==> hfu_false pins guards a b
Proof strip_tac >> simp[hfu_false_def]
QED

(* Every requested pruning decision in a successful archived tree already
   had a verdict. At another cut only the checked leaves can change. *)
Theorem hfc_old_tree_recut:
  !t i pins guards. hfc_old_tree base goal choices i pins guards t ==>
    (hfu_tree now target choices i pins guards t <=>
     hfc_old_tree now target choices i pins guards t)
Proof
  Induct >> simp[hfc_old_tree_def,hfu_tree_def] >>
  rpt gen_tac >> Cases_on `MEM (2*i+1) choices` >>
  Cases_on `MEM (2*i) choices` >> simp[] >> metis_tac[hfc_old_false]
QED

Theorem hfc_old_check_recut:
  hfc_old_check n G env p slots base cert ==>
  (hfu_check n G env p slots now cert <=> hfc_old_check n G env p slots now cert)
Proof
  simp[hfc_old_check_def,hfu_check_def,LET_THM] >> metis_tac[hfc_old_tree_recut]
QED

Theorem hfc_old_check_preserved:
  hfc_old_check n G env p slots base cert ==> hfu_check n G env p slots base cert
Proof metis_tac[hfc_old_check_recut]
QED

(* These three conjuncts are precisely the right-hand side of the wire
   theorem hfw_positive_packet. The receiving cut and archived bytes thus
   determine the same descriptor, including after a change of cut. *)
Theorem hfc_old_positive_recut:
  hfc_old_check n G (MAP RLit vs) p slots old cert ==>
  ((hfc_enter n G vs p slots now /\ hfu_check n G (MAP RLit vs) p slots now cert /\
    hd_residue now (hfc_view G vs p slots (TAKE n cert)) = answer) <=>
   (hfc_enter n G vs p slots now /\ hfc_old_check n G (MAP RLit vs) p slots now cert /\
    hd_residue now (hfc_view G vs p slots (TAKE n cert)) = answer))
Proof metis_tac[hfc_old_check_recut]
QED
