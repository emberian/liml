Theory sectionDisclosureDialogue
Ancestors observationJointDialogue list rich_list pair option arithmetic combin

(* A deterministic client picks its next question from the public journal.
   Only this one question needs a menu entry, so the installed interface
   may be a predicate over an infinite query type. *)
Definition sdd_menu_def:
  sdd_menu installed choose past =
    case choose past of NONE => [] | SOME q => if installed q then [q] else []
End

Definition sdd_play_def:
  sdd_play fuel installed read choose past =
    FST (ojd_play (REPLICATE fuel choose) (sdd_menu installed choose)
                  (K read) (K ()) past)
End

Triviality sdd_cons:
  FST (ojd_cons event result) = event :: FST result
Proof Cases_on `result` >> simp[ojd_cons_def]
QED

Theorem sdd_play_step:
  sdd_play 0 installed read choose past = [] /\
  sdd_play (SUC n) installed read choose past =
    case choose past of
      NONE => []
    | SOME q =>
        if installed q then
          (q,read q) :: sdd_play n installed read choose (past ++ [(q,read q)])
        else []
Proof
  simp[sdd_play_def,ojd_play_def,REPLICATE] >>
  Cases_on `choose past` >> simp[ojd_play_def,sdd_menu_def,sdd_cons] >>
  Cases_on `installed x` >> simp[sdd_cons]
QED

Definition sdd_allowed_def:
  sdd_allowed installed choose <=> !past q. choose past = SOME q ==> installed q
End

(* Even a client that attempts an uninstalled question cannot observe
   its implementation. Both copies stop at that question. *)
Theorem sdd_agreement:
  (!q. installed q ==> left q = right q) ==>
  !fuel past. sdd_play fuel installed left choose past =
              sdd_play fuel installed right choose past
Proof
  strip_tac >> Induct >> simp[sdd_play_step] >> gen_tac >>
  Cases_on `choose past` >> simp[] >> Cases_on `installed x` >> simp[]
QED

Theorem sdd_one_query:
  sdd_play 1 installed read (K (SOME q)) [] =
    if installed q then [(q,read q)] else []
Proof once_rewrite_tac[ONE] >> simp[sdd_play_step]
QED

Theorem sdd_distinguishing_query:
  installed q /\ left q <> right q ==>
    sdd_allowed installed (K (SOME q)) /\
    sdd_play 1 installed left (K (SOME q)) [] <>
    sdd_play 1 installed right (K (SOME q)) []
Proof simp[sdd_allowed_def,sdd_one_query]
QED

Theorem sdd_full_abstraction:
  (!q. installed q ==> left q = right q) <=>
  !choose fuel. sdd_allowed installed choose ==>
    sdd_play fuel installed left choose [] = sdd_play fuel installed right choose []
Proof
  eq_tac >- metis_tac[sdd_agreement] >>
  metis_tac[sdd_distinguishing_query]
QED

(* An installed read may itself return a refusal. Choosing a result type
   with an explicit denial keeps a reported refusal distinguishable from
   an absent method, even when the two implementations have the same data. *)
Theorem sdd_denied_or_uncallable:
  sdd_play 1 installed (read:'q -> 'a option) (K (SOME q)) [] = [(q,NONE)] <=>
  installed q /\ read q = NONE
Proof Cases_on `installed q` >> simp[sdd_one_query]
QED

(* A client that distinguishes the readings has actually issued a
   separating question. Replaying that single logged question suffices,
   even if the original client chose it after a long common prefix. *)
Theorem sdd_used_separator:
  !fuel past.
    sdd_play fuel installed left choose past <> sdd_play fuel installed right choose past ==>
    ?q. MEM (q,left q) (sdd_play fuel installed left choose past) /\ installed q /\
        sdd_play 1 installed left (K (SOME q)) [] <>
        sdd_play 1 installed right (K (SOME q)) []
Proof
  Induct >> simp[sdd_play_step] >> gen_tac >>
  Cases_on `choose past` >> simp[] >> Cases_on `installed x` >> simp[] >>
  Cases_on `left x = right x` >> simp[]
  >- metis_tac[]
  >> rpt strip_tac >> qexists_tac `x` >> simp[sdd_one_query]
QED
