Theory presentedClockComparisonWiden
Ancestors presentedClockComparisonMemory presentedClockStreamGuards presentedClockStreaming
          presentedClockObservation option list pair

(* The cut supplies a predicate on possible physical sources. Equality of
   the archived observable name further narrows that set. *)
Definition pcsk_cases_def:
  pcsk_cases xs ns old read k eligible =
    FILTER (λx. eligible x /\ pcsk_rep xs ns old read x = k) xs
End

Datatype:
  pcsk_outcome = PCSKEmpty | PCSKReady 'a | PCSKAsk 'b 'b
End

Definition pcsk_classify_def:
  pcsk_classify key [] = PCSKEmpty /\
  pcsk_classify key (x::xs) =
    case FIND (λy. key x <> key y) xs of
      NONE => PCSKReady (key x)
    | SOME y => PCSKAsk x y
End

Definition pcsk_widen_def:
  pcsk_widen xs ns old read expanded k eligible =
    pcsk_classify (pcsk_rep xs ns old expanded) (pcsk_cases xs ns old read k eligible)
End

Theorem pcsk_cases_exact:
  MEM x (pcsk_cases xs ns old read k eligible) <=>
  MEM x xs /\ eligible x /\ pcsk_rep xs ns old read x = k
Proof simp[pcsk_cases_def,MEM_FILTER] >> metis_tac[]
QED

Triviality pcsk_find_none:
  !ls. FIND p ls = NONE <=> !x. MEM x ls ==> ~p x
Proof Induct >> simp[FIND_thm] >> rw[] >> metis_tac[]
QED
Triviality pcsk_find_some:
  !ls z. FIND p ls = SOME z ==> MEM z ls /\ p z
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem pcsk_empty:
  pcsk_classify key cs = PCSKEmpty <=> cs = []
Proof Cases_on `cs` >> simp[pcsk_classify_def] >> Cases_on `FIND (λy. key h <> key y) t` >> simp[]
QED

Theorem pcsk_ready:
  pcsk_classify key cs = PCSKReady k <=>
  cs <> [] /\ !x. MEM x cs ==> key x = k
Proof
  Cases_on `cs` >> simp[pcsk_classify_def] >> Cases_on `FIND (λy. key h <> key y) t` >>
  gvs[pcsk_find_none] >- metis_tac[] >> drule pcsk_find_some >> simp[] >> metis_tac[]
QED

Triviality pcsk_ask_pair:
  pcsk_classify key cs = PCSKAsk x y ==>
  MEM x cs /\ MEM y cs /\ key x <> key y
Proof
  Cases_on `cs` >> simp[pcsk_classify_def] >> Cases_on `FIND (λy. key h <> key y) t` >>
  gvs[] >> strip_tac >> gvs[] >> drule pcsk_find_some >> simp[]
QED

Theorem pcsk_ask_exists:
  (?x y. pcsk_classify key cs = PCSKAsk x y) <=>
  ?a b. MEM a cs /\ MEM b cs /\ key a <> key b
Proof
  eq_tac >- metis_tac[pcsk_ask_pair] >>
  Cases_on `pcsk_classify key cs` >> gvs[pcsk_empty,pcsk_ready] >> metis_tac[]
QED

Theorem pcsk_ask_separates:
  pcr_chart xs ns old /\ pcsk_widen xs ns old read expanded k eligible = PCSKAsk x y ==>
  MEM x xs /\ eligible x /\ pcsk_rep xs ns old read x = k /\
  MEM y xs /\ eligible y /\ pcsk_rep xs ns old read y = k /\
  ?w. pco_legal ns w /\ expanded (pcr_eval old w x) <> expanded (pcr_eval old w y)
Proof
  strip_tac >> fs[pcsk_widen_def] >> drule pcsk_ask_pair >> simp[pcsk_cases_exact] >>
  strip_tac >> gvs[] >> `~pcsb_indist ns old expanded x y` by metis_tac[pcsk_rep_exact] >>
  fs[pcsb_indist_def] >> metis_tac[]
QED

Theorem pcsk_ready_widen:
  pcr_chart xs ns old /\ MEM z (pcsk_cases xs ns old read k eligible) ==>
  (pcsk_widen xs ns old read expanded k eligible = PCSKReady (pcsk_rep xs ns old expanded z) <=>
   !x. MEM x (pcsk_cases xs ns old read k eligible) ==> pcsb_indist ns old expanded x z)
Proof
  strip_tac >> `pcsk_cases xs ns old read k eligible <> []` by (strip_tac >> fs[]) >>
  simp[pcsk_widen_def,pcsk_ready] >> fs[pcsk_cases_exact] >> metis_tac[pcsk_rep_exact]
QED

(* A proposed added method is derivable at every cut precisely when the
   old quotient refines its observation across all future words. The
   decoder is executable: evaluate the new canonicalizer on the old name. *)
Theorem pcsk_global_extension:
  pcr_chart xs ns old ==>
  ((!x. MEM x xs ==>
       pcsk_rep xs ns old expanded (pcsk_rep xs ns old read x) =
       pcsk_rep xs ns old expanded x) <=>
   !x y. MEM x xs /\ MEM y xs /\ pcsb_indist ns old read x y ==>
         pcsb_indist ns old expanded x y)
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> `pcsk_rep xs ns old read x = pcsk_rep xs ns old read y`
        by metis_tac[pcsk_rep_exact] >> metis_tac[pcsk_rep_exact]) >>
  rpt strip_tac >>
  `MEM (pcsk_rep xs ns old read x) xs /\ pcsb_indist ns old read x (pcsk_rep xs ns old read x)`
    by metis_tac[pcsk_paid_rep] >>
  metis_tac[pcsk_rep_exact]
QED

Theorem pcsk_any_decoder:
  pcr_chart xs ns old ==>
  ((?decode. !x. MEM x xs ==> decode (pcsk_rep xs ns old read x) = pcsk_rep xs ns old expanded x) <=>
   !x. MEM x xs ==> pcsk_rep xs ns old expanded (pcsk_rep xs ns old read x) =
                    pcsk_rep xs ns old expanded x)
Proof
  strip_tac >> eq_tac >-
   (strip_tac >> pure_rewrite_tac[pcsk_global_extension |> UNDISCH] >>
    rpt strip_tac >> metis_tac[pcsk_rep_exact]) >>
  strip_tac >> qexists_tac `pcsk_rep xs ns old expanded` >> simp[]
QED

Theorem pcsk_add_method:
  pcsb_indist ns old (λx. (read x,added x)) a b <=>
  pcsb_indist ns old read a b /\ pcsb_indist ns old added a b
Proof simp[pcsb_indist_def] >> metis_tac[]
QED
