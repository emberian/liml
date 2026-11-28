Theory presentedClockObservation
Ancestors scopedInteractionDescent list pair option

(* A letter has its direction first; words apply from left to right.
   Occurrences can carry any HOL type. Equations do not identify an
   arbitrary action with the identity: only the indicated two words
   and their substitutions are identified. *)
Definition pco_letter_def:
  pco_letter pos neg (forward,g:num) x = if forward then pos g x else neg g x
End
Definition pco_legal_def:
  pco_legal (names:num list) w <=> EVERY (λs:bool#num. MEM (SND s) names) w
End
Definition pco_word_def:
  pco_word pos neg [] x = x /\
  pco_word pos neg (s::w) x = pco_word pos neg w (pco_letter pos neg s x)
End
Theorem pco_word_append:
  !w x. pco_word f g (w ++ v) x = pco_word f g v (pco_word f g w x)
Proof Induct >> simp[pco_word_def]
QED
Definition pco_wf_def:
  pco_wf points names pos neg rels <=>
    (!g x. MEM g names /\ MEM x points ==>
       MEM (pos g x) points /\ MEM (neg g x) points /\
       neg g (pos g x) = x /\ pos g (neg g x) = x) /\
    (!u v. MEM (u,v) rels ==> pco_legal names u /\ pco_legal names v)
End
Theorem pco_letter_member:
  pco_wf ps ns f g rs /\ MEM (SND s) ns /\ MEM x ps ==> MEM (pco_letter f g s x) ps
Proof Cases_on `s` >> simp[pco_wf_def,pco_letter_def] >> rw[] >> metis_tac[]
QED
Theorem pco_word_member:
  pco_wf ps ns f g rs ==> !w x. pco_legal ns w /\ MEM x ps ==> MEM (pco_word f g w x) ps
Proof strip_tac >> Induct >> simp[pco_legal_def,pco_word_def] >> metis_tac[pco_letter_member,pco_legal_def]
QED
Datatype:
  pco_cell = PCOStep num 'a ((bool # num) list) bool
End
Definition pco_endpoints_def:
  pco_endpoints ps ns f g rs (PCOStep index pivot suffix rev) =
    if index < LENGTH rs /\ MEM pivot ps /\ pco_legal ns suffix then
      let u = FST (EL index rs); v = SND (EL index rs) in
      if pco_legal ns u /\ pco_legal ns v then
        let x = pco_word f g (u ++ suffix) pivot;
            y = pco_word f g (v ++ suffix) pivot in
        SOME (if rev then (y,x) else (x,y))
      else NONE
    else NONE
End
Definition pco_check_def:
  pco_check ps ns f g rs x [] = SOME x /\
  pco_check ps ns f g rs x (s::more) =
    case pco_endpoints ps ns f g rs s of
      NONE => NONE | SOME (u,v) => if x = u then pco_check ps ns f g rs v more else NONE
End
Definition pco_related_def:
  pco_related ps ns f g rs x y <=> ?cells. pco_check ps ns f g rs x cells = SOME y
End
Theorem pco_cons:
  pco_check ps ns f g rs x (s::cells) = SOME y <=>
  ?z. pco_endpoints ps ns f g rs s = SOME (x,z) /\ pco_check ps ns f g rs z cells = SOME y
Proof Cases_on `pco_endpoints ps ns f g rs s` >> simp[pco_check_def] >>
  PairCases_on `x'` >> simp[] >> rw[] >> metis_tac[]
QED
Theorem pco_check_append:
  !c x. pco_check ps ns f g rs x (c ++ d) =
         OPTION_BIND (pco_check ps ns f g rs x c) (λy. pco_check ps ns f g rs y d)
Proof Induct >> simp[pco_check_def] >> rpt gen_tac >>
  Cases_on `pco_endpoints ps ns f g rs h` >> simp[] >> PairCases_on `x'` >> simp[] >> rw[]
QED
Definition pco_turn_def:
  pco_turn (PCOStep i x w r) = PCOStep i x w (~r)
End
Theorem pco_turn_ends:
  pco_endpoints ps ns f g rs (pco_turn s) = SOME (y,x) <=>
  pco_endpoints ps ns f g rs s = SOME (x,y)
Proof Cases_on `s` >> simp[pco_endpoints_def,pco_turn_def,LET_THM] >> rw[] >> metis_tac[]
QED
Theorem pco_reverse_check:
  !cs x y. pco_check ps ns f g rs x cs = SOME y ==>
    pco_check ps ns f g rs y (REVERSE (MAP pco_turn cs)) = SOME x
Proof
  Induct >- simp[pco_check_def] >> rpt gen_tac >> simp[pco_cons] >> strip_tac >>
  `pco_check ps ns f g rs y (REVERSE (MAP pco_turn cs)) = SOME z` by metis_tac[] >>
  `pco_endpoints ps ns f g rs (pco_turn h) = SOME (z,x)` by simp[pco_turn_ends] >>
  simp[pco_check_append,pco_check_def]
QED
Theorem pco_equivalence:
  (!x. pco_related ps ns f g rs x x) /\
  (!x y. pco_related ps ns f g rs x y ==> pco_related ps ns f g rs y x) /\
  (!x y z. pco_related ps ns f g rs x y /\ pco_related ps ns f g rs y z ==> pco_related ps ns f g rs x z)
Proof
  simp[pco_related_def] >> rpt conj_tac
  >- metis_tac[pco_check_def]
  >- metis_tac[pco_reverse_check] >>
  rpt gen_tac >> strip_tac >> rename1 `pco_check _ _ _ _ _ x xs = SOME y` >>
  rename1 `pco_check _ _ _ _ _ y ys = SOME z` >>
  qexists_tac `xs ++ ys` >> simp[pco_check_append]
QED
Theorem pco_class_eq:
  (pco_related ps ns f g rs x = pco_related ps ns f g rs y) <=> pco_related ps ns f g rs x y
Proof simp[FUN_EQ_THM] >> metis_tac[pco_equivalence]
QED
Definition pco_push_def:
  pco_push suffix (PCOStep i x old r) = PCOStep i x (old ++ suffix) r
End
Theorem pco_push_ends:
  pco_legal ns w /\ pco_endpoints ps ns f g rs s = SOME (x,y) ==>
  pco_endpoints ps ns f g rs (pco_push w s) = SOME (pco_word f g w x,pco_word f g w y)
Proof
  Cases_on `s` >> simp[pco_endpoints_def,pco_push_def,pco_legal_def,pco_word_append,LET_THM] >>
  rpt strip_tac >> fs[AllCaseEqs()] >> simp[]
QED
Theorem pco_push_check:
  pco_legal ns w ==> !cs x y. pco_check ps ns f g rs x cs = SOME y ==>
  pco_check ps ns f g rs (pco_word f g w x) (MAP (pco_push w) cs) = SOME (pco_word f g w y)
Proof strip_tac >> Induct >- simp[pco_check_def] >> simp[pco_cons] >> metis_tac[pco_push_ends]
QED
Theorem pco_stable:
  pco_legal ns w /\ pco_related ps ns f g rs x y ==>
  pco_related ps ns f g rs (pco_word f g w x) (pco_word f g w y)
Proof simp[pco_related_def] >> metis_tac[pco_push_check]
QED
