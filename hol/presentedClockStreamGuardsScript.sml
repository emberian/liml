Theory presentedClockStreamGuards
Ancestors presentedClockStreaming presentedClockObservationSquares presentedClockObservation
          presentedClockPermutation observationJointDialogue frontierClosure
          rich_list list pair option arithmetic

(* The receiver supplies a site, and a future word transports that site
   through the receiver's own action. Asking for all receiving sites makes
   their renaming invisible to this decision; the source action still
   determines which suspended comparisons a future reader can separate. *)
Definition pcsb_indist_def:
  pcsb_indist ns old read x y <=>
    !w. pco_legal ns w ==> read (pcr_eval old w x) = read (pcr_eval old w y)
End

Theorem pcsb_comparison_exact:
  pcr_chart ys ms fresh /\ (!w. pco_legal ns w ==> pco_legal ms (translate w)) ==>
  ((!w y. pco_legal ns w /\ MEM y ys ==>
      read (pcr_carry old fresh f w (translate w) y) =
      read (pcr_carry old fresh h w (translate w) y)) <=>
   !y. MEM y ys ==> pcsb_indist ns old read (f y) (h y))
Proof
  strip_tac >> simp[pcsb_indist_def] >> eq_tac >> rpt strip_tac
  >- (qpat_x_assum `!w y. _` (qspecl_then [`w`,`pcr_eval fresh (translate w) y`] mp_tac) >>
      metis_tac[pcr_members,pcr_receipt]) >>
  simp[pcr_carry_def] >> metis_tac[pcr_members,pcs_inverse_legal]
QED

(* Compile synchronized word reachability to the existing finite fact
   saturator. Each signed command contributes a unary rule at each pair
   of source occurrences. Equality of all reached readings covers words
   of unbounded length without enumerating permutations of a whole table. *)
Definition pcsb_letters_def:
  pcsb_letters ns = FLAT (MAP (λg. [(T,g);(F,g)]) ns)
End
Definition pcsb_pairs_def:
  pcsb_pairs roster = FLAT (MAP (λx. MAP (λy. (x,y)) roster) roster)
End
Definition pcsb_step_def:
  pcsb_step old letter (x,y) =
    (pcr_eval old [letter] x,pcr_eval old [letter] y)
End
Definition pcsb_rules_def:
  pcsb_rules roster ns old =
    FLAT (MAP (λs. MAP (λp. ([p],pcsb_step old s p)) (pcsb_pairs roster)) (pcsb_letters ns))
End
Definition pcsb_memory_def:
  pcsb_memory roster ns old starts read =
    EVERY (λ(x,y). read x = read y) (fc_close (pcsb_rules roster ns old) starts)
End

Triviality pcsb_letter_member:
  MEM s (pcsb_letters ns) <=> MEM (SND s) ns
Proof
  Induct_on `ns` >> simp[pcsb_letters_def] >> Cases_on `s` >> Cases_on `q` >>
  fs[pcsb_letters_def] >> metis_tac[]
QED

Triviality pcsb_rule_member:
  MEM (body,b) (pcsb_rules roster ns old) <=>
  ?x y s. MEM x roster /\ MEM y roster /\ MEM (SND s) ns /\
          body = [(x,y)] /\ b = pcsb_step old s (x,y)
Proof
  simp[pcsb_rules_def,pcsb_pairs_def,MEM_FLAT,MEM_MAP,PULL_EXISTS,pcsb_letter_member] >>
  metis_tac[]
QED

Triviality pcsb_close_step:
  MEM x roster /\ MEM y roster /\ MEM (SND s) ns /\
  MEM (x,y) (fc_close (pcsb_rules roster ns old) starts) ==>
  MEM (pcsb_step old s (x,y)) (fc_close (pcsb_rules roster ns old) starts)
Proof
  strip_tac >>
  `fc_closed (pcsb_rules roster ns old) (λp. MEM p (fc_close (pcsb_rules roster ns old) starts))`
    by metis_tac[fc_least_closure] >>
  `MEM ([(x,y)],pcsb_step old s (x,y)) (pcsb_rules roster ns old)` by
    (pure_rewrite_tac[pcsb_rule_member] >> metis_tac[]) >>
  fs[fc_closed_def] >> first_x_assum (qspecl_then [`[(x,y)]`,`pcsb_step old s (x,y)`] mp_tac) >> simp[]
QED

Triviality pcsb_close_word:
  pcr_chart roster ns old ==>
  !w x y. pco_legal ns w /\ MEM x roster /\ MEM y roster /\
     MEM (x,y) (fc_close (pcsb_rules roster ns old) starts) ==>
     MEM (pcr_eval old w x,pcr_eval old w y) (fc_close (pcsb_rules roster ns old) starts)
Proof
  strip_tac >> Induct >- simp[pcr_eval_def,pco_word_def] >>
  rpt strip_tac >>
  `MEM (SND h) ns /\ pco_legal ns w /\ pco_legal ns [h]` by fs[pco_legal_def] >>
  `MEM (pcsb_step old h (x,y)) (fc_close (pcsb_rules roster ns old) starts)`
    by metis_tac[pcsb_close_step] >>
  fs[pcsb_step_def] >> `h::w = [h] ++ w` by simp[] >>
  pop_assum SUBST1_TAC >> simp[pcr_eval_def,pco_word_append] >>
  fs[pcr_eval_def,pcr_chart_def] >> metis_tac[pco_word_member]
QED

Definition pcsb_reachable_def:
  pcsb_reachable old ns starts p <=>
    ?x y w. MEM (x,y) starts /\ pco_legal ns w /\
            p = (pcr_eval old w x,pcr_eval old w y)
End

Triviality pcsb_reachable_seed:
  MEM (x,y) starts ==> pcsb_reachable old ns starts (x,y)
Proof
  rw[pcsb_reachable_def] >> qexistsl_tac [`x`,`y`,`[]`] >>
  simp[pco_legal_def,pcr_eval_def,pco_word_def]
QED

Triviality pcsb_reachable_step:
  pcsb_reachable old ns starts (x,y) /\ MEM (SND s) ns ==>
  pcsb_reachable old ns starts (pcsb_step old s (x,y))
Proof
  simp[pcsb_reachable_def] >> rpt strip_tac >> gvs[] >>
  qexistsl_tac [`x'`,`y'`,`w ++ [s]`] >>
  fs[pcsb_step_def,pcr_eval_def,pco_word_append,pco_legal_def]
QED

Theorem pcsb_reaches:
  pcr_chart roster ns old /\ EVERY (λ(x,y). MEM x roster /\ MEM y roster) starts ==>
  (MEM p (fc_close (pcsb_rules roster ns old) starts) <=>
    ?x y w. MEM (x,y) starts /\ pco_legal ns w /\
             p = (pcr_eval old w x,pcr_eval old w y))
Proof
  strip_tac >> eq_tac
  >- (pure_rewrite_tac[GSYM pcsb_reachable_def] >>
      `EVERY (pcsb_reachable old ns starts) starts`
        by (simp[EVERY_MEM,FORALL_PROD,pcsb_reachable_seed]) >>
      `fc_closed (pcsb_rules roster ns old) (pcsb_reachable old ns starts)`
        by (simp[fc_closed_def,pcsb_rule_member,PULL_EXISTS] >> metis_tac[pcsb_reachable_step]) >>
      `EVERY (pcsb_reachable old ns starts) (fc_close (pcsb_rules roster ns old) starts)`
        by metis_tac[fc_least_closure] >> fs[EVERY_MEM]) >>
  rpt strip_tac >> gvs[] >> irule pcsb_close_word >> simp[] >>
  fs[EVERY_MEM,FORALL_PROD] >> metis_tac[fc_least_closure]
QED

Theorem pcsb_memory_exact:
  pcr_chart roster ns old /\ EVERY (λ(x,y). MEM x roster /\ MEM y roster) starts ==>
  (pcsb_memory roster ns old starts read <=>
   !x y. MEM (x,y) starts ==> pcsb_indist ns old read x y)
Proof
  strip_tac >> simp[pcsb_memory_def,EVERY_MEM,FORALL_PROD,pcsb_reaches,pcsb_indist_def] >>
  metis_tac[]
QED
