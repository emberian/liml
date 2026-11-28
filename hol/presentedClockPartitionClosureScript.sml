Theory presentedClockPartitionClosure
Ancestors presentedClockObservationLaws presentedClockObservation list pair arithmetic

(* Each letter is tested at a point and at its proposed representative.
   A fixed representative connects any two equal labels, so one scan per
   letter suffices even for classes containing many positions. *)
Definition pcp_letter_ok_def:
  pcp_letter_ok points rep move =
    EVERY (λx. rep (move x) = rep (move (rep x))) points
End

Definition pcp_closed_def:
  pcp_closed n ns f g rs rep =
    let points = GENLIST I n in
    EVERY (λa. pcp_letter_ok points rep (f a) /\
               pcp_letter_ok points rep (g a)) ns /\
    EVERY (λ(u,v). EVERY (λx. rep (pco_word f g u x) =
                              rep (pco_word f g v x)) points) rs
End

Theorem pcp_point[simp]:
  MEM x (GENLIST I n) <=> x < n
Proof simp[MEM_GENLIST]
QED

Theorem pcp_closed_spec:
  pcp_closed n ns f g rs rep <=>
    (!s x. MEM (SND s) ns /\ x < n ==>
      rep (pco_letter f g s x) = rep (pco_letter f g s (rep x))) /\
    (!u v x. MEM (u,v) rs /\ x < n ==>
      rep (pco_word f g u x) = rep (pco_word f g v x))
Proof
  simp[pcp_closed_def,pcp_letter_ok_def,EVERY_MEM,FORALL_PROD,pco_letter_def] >>
  eq_tac >> rpt strip_tac >> gvs[] >>
  TRY (Cases_on `p_1` >> gvs[] >> NO_TAC) >>
  metis_tac[]
QED

(* Relations on finite positions extend to total relations on naturals
   by making each unused index a singleton. This lets the generic least
   congruence theorem apply without any out-of-domain action assumptions. *)
Definition pcp_inside_def:
  pcp_inside n rep x y <=> x = y \/ x < n /\ y < n /\ rep x = rep y
End

Theorem pcp_closed_upper:
  pco_wf (GENLIST I n) ns f g rs /\ pcp_closed n ns f g rs rep ==>
  !x y. pco_related (GENLIST I n) ns f g rs x y ==> rep x = rep y
Proof
  strip_tac >>
  `pcl_congruence (GENLIST I n) ns f g rs (pcp_inside n rep)` suffices_by
    metis_tac[pcl_least,pcp_inside_def] >>
  fs[pcp_closed_spec] >>
  simp[pcl_congruence_def,pcp_inside_def] >> rpt conj_tac >> rpt strip_tac >>
  gvs[] >> metis_tac[pco_letter_member,pco_word_member,pcp_point]
QED

Theorem pcp_closed_necessary:
  pco_wf (GENLIST I n) ns f g rs /\
  (!x. x < n ==> rep x < n /\ rep (rep x) = rep x) /\
  (!x y. x < n /\ y < n ==>
    (rep x = rep y <=> pco_related (GENLIST I n) ns f g rs x y)) ==>
  pcp_closed n ns f g rs rep
Proof
  strip_tac >>
  simp[pcp_closed_spec] >> conj_tac
  >- (rpt strip_tac >>
      `rep x < n /\ rep (rep x) = rep x` by metis_tac[] >>
      `pco_related (GENLIST I n) ns f g rs x (rep x)` by metis_tac[] >>
      `pco_legal ns [s]` by simp[pco_legal_def] >>
      `pco_related (GENLIST I n) ns f g rs (pco_word f g [s] x)
           (pco_word f g [s] (rep x))` by metis_tac[pco_stable] >>
      fs[pco_word_def] >>
      `pco_letter f g s x < n /\ pco_letter f g s (rep x) < n`
        by metis_tac[pco_letter_member,pcp_point] >>
      metis_tac[]) >>
  rpt strip_tac >>
  `pco_legal ns u /\ pco_legal ns v` by metis_tac[pco_wf_def] >>
  `pco_word f g u x < n /\ pco_word f g v x < n`
    by metis_tac[pco_word_member,pcp_point] >>
  metis_tac[pcl_relation,pcp_point]
QED
