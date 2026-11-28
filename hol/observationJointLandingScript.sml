Theory observationJointLanding
Ancestors observationJointDialogue fiberSections residentFamilies foliationHistoryLanguage
          list pair option arithmetic carryAlgebra

(* A ticket indexes the chosen physical occurrence in the filtered
   destination list. It is never interpreted as an independent ordinal in
   each published chart. An empty posterior has its own outcome. *)
Datatype: ojl_cut = OJLUnreachable | OJLGuard | OJLReady (num list)
End

Definition ojl_open_def:
  ojl_open depth menu read finish see close allow pin key src dst tape =
    let origins = ojd_origins menu read pin key src tape in
      if origins = [] then OJLUnreachable else
        case ojd_lands depth menu read finish see close allow origins dst tape of
          [] => OJLGuard | j::rest => OJLReady (j::rest)
End

Triviality ojl_some_member:
  xs <> [] <=> ?x. MEM x xs
Proof Cases_on `xs` >> simp[] >> metis_tac[]
QED

Triviality ojl_open_guard:
  ojl_open n menu read finish see close allow pin key src dst tape = OJLGuard <=>
   ojd_origins menu read pin key src tape <> [] /\
   ojd_lands n menu read finish see close allow (ojd_origins menu read pin key src tape) dst tape = []
Proof
  simp[ojl_open_def,LET_THM] >>
  Cases_on `ojd_origins menu read pin key src tape = []` >> simp[] >>
  BasicProvers.TOP_CASE_TAC >> simp[]
QED

Triviality ojl_empty:
  (xs = []) <=> !x. ~MEM x xs
Proof metis_tac[ojl_some_member]
QED

Theorem ojl_guard:
  ojl_open n menu read finish see close allow pin key src dst tape = OJLGuard <=>
   (?i. MEM i src /\ pin i = key /\ ojd_replays menu (read i) [] tape) /\
   !j. MEM j dst ==> ~ojd_replays menu (see j) [] tape \/
     ?i. MEM i src /\ pin i = key /\ ojd_replays menu (read i) [] tape /\
       (~allow i j \/ ?asks. LENGTH asks <= n /\
         ojd_play asks menu (read i) (finish i) tape <>
         ojd_play asks menu (see j) (close j) tape)
Proof
  pure_rewrite_tac[ojl_open_guard] >>
  simp_tac bool_ss [ojl_some_member,ojl_empty,ojd_physical_landing,ojd_origins_def,MEM_FILTER] >>
  metis_tac[]
QED

(* Transport of a locally encoded dependent reply demands equality in the
   decoded fiber at each permitted stop. Reply codes may differ between
   physical occurrences. The second condition below is precisely descent
   of that witness, separately from recovery of the continuing interaction. *)
Triviality ojl_independent:
  (?f g. P g /\ Q f) <=> (?g. P g) /\ ?f. Q f
Proof metis_tac[]
QED

Theorem ojl_chart_descent:
  section_cover X active pin /\ section_chart active pin A B dec enc /\
  fam_section active B localReply ==>
  ((?decoder globalReply.
      section_represents X active pin A enc localReply globalReply /\
      !i asks. active i /\ LENGTH asks <= n ==>
        decoder (pin i) asks = ojd_play asks menu (read i) (finish i) tape) <=>
   section_compatible active pin dec localReply /\
   !i j. active i /\ active j /\ pin i = pin j ==>
     ojd_same n menu (read i) (finish i) (read j) (finish j) tape)
Proof
  strip_tac >>
  drule_all section_descent_iff >> strip_tac >> simp[ojl_independent,ojd_decoder]
QED

(* The old section and its open continuation are both supplied explicitly.
   Given a keyed physical lift, global witnesses are computed by unwrapping
   that particular chart. A choice-free compatibility test makes any
   supplied lift observationally interchangeable. *)
Theorem ojl_keyed_witness:
  section_splitting X active pin lift /\ (!i. active i ==> X (pin i)) /\
  section_chart active pin A B dec enc /\ fam_section active B localReply /\
  section_compatible active pin dec localReply /\
  (!i j. active i /\ active j /\ pin i = pin j ==>
     ojd_same n menu (read i) (finish i) (read j) (finish j) tape) ==>
  section_represents X active pin A enc localReply (section_glue lift dec localReply) /\
  !i asks. active i /\ LENGTH asks <= n ==>
     ojd_play asks menu (read (lift (pin i))) (finish (lift (pin i))) tape =
     ojd_play asks menu (read i) (finish i) tape
Proof
  strip_tac >> conj_tac >- metis_tac[section_glue_split] >>
  fs[section_splitting_def,ojd_all_continuations] >> metis_tac[]
QED
