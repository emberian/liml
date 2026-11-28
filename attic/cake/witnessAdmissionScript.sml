Theory witnessAdmission
Ancestors
  vatWire clockClass observerRepair witnessScope commonWitness witnessBinding residentExecution witnessHole
  residentSource residentExpr list pair option

(* The owner obtains the class from its checked projection (command 15),
   then looks up the immutable acceptance contract of each returned event.
   A certificate and the owner encode their entire claims in scope_words.
   Command 14 compares those encodings and checks one candidate throughout
   the current class. It can reject a sound theorem about a previous cut. *)
Theorem resident_witness_admission:
  EVERY (\row. LENGTH row = 7) catalog /\
  clock_class aid leafOnly level grp ranks edges catalog = SOME members ==>
  let current_cases = MAP (\r. (catalog_id r,offers (catalog_id r))) members in
     vat_wire (class_packet aid leafOnly level grp ranks edges catalog) = 1 :: FLAT members /\
     ((vat_wire (common_packet w (scope_words recorded certified_cases)
                    (scope_words live_scope current_cases) current_cases) = [1;0]) <=>
      recorded = live_scope /\ certified_cases = current_cases /\ members <> [] /\
      !r. MEM r catalog /\ catalog_group r = grp /\
          (?a. MEM a catalog /\ catalog_group a = grp /\ catalog_id a = aid) /\
          (?t. rank_of aid ranks = SOME t /\ rank_of (catalog_id r) ranks = SOME t /\
               (if leafOnly then t = level else t <= level)) ==>
          MEM w (offers (catalog_id r)))
Proof
  strip_tac >>
  simp[LET_THM,wire_clock_class,native_common_witness_iff,scope_words_injective] >>
  drule clock_class_exact >>
  simp[MEM_MAP,FORALL_PROD] >> metis_tac[]
QED

(* The incoming certificate can even name the same cut and same member ids:
   changing the terms accepted by any member changes the finite judgment. *)
Theorem wire_rejects_changed_claim:
  (recorded <> live_scope \/ certified_cases <> current_cases) ==>
  vat_wire (common_packet w (scope_words recorded certified_cases)
              (scope_words live_scope current_cases) current_cases) = [1;1]
Proof
  simp[wire_common_witness,common_decision_def,scope_words_injective] >> metis_tac[]
QED

(* Two snapshots can present the same ordered cut, group members and offered
   values. An old theorem still names its particular history and grading. *)
Theorem same_visible_cut_changed_root_or_clock:
  (root1 <> root2 \/ ranks1 <> ranks2) ==>
  let past = cut_scope owner actor aid root1 grp level mode quant ranks1 cut members in
  let now = cut_scope owner actor aid root2 grp level mode quant ranks2 cut members in
    vat_wire (common_packet w (scope_words past cases) (scope_words now cases) cases) = [1;1]
Proof
  simp[LET_THM,wire_common_witness,common_decision_def,scope_words_injective,
       cut_scope_injective] >> metis_tac[]
QED

(* Replay establishes the incoming claim. The native admission gate is
   consulted at delivery and again when a continuation reads the binding. *)
Theorem checked_delivery_and_use_wire:
  (read_guard (s2,c2) (return_guard replay pending (s1,c1) (ticket,s0,c0) w p) =
   SOME answer <=>
   pending = (ticket,s0,c0) /\ replay (s0,c0) w p /\ answer = w /\
   vat_wire (common_packet w (scope_words s0 c0) (scope_words s1 c1) c1) = [1;0] /\
   vat_wire (common_packet w (scope_words s0 c0) (scope_words s2 c2) c2) = [1;0])
Proof
  simp[return_then_read,native_common_witness_iff,scope_words_injective] >> metis_tac[]
QED

(* An authored instruction evaluates only after all the guard slots it
   mentions have a replayed certificate and a native common-witness verdict.
   Each candidate is subsequently encoded as a literal in the command 8
   tape. The ordinary custody environment is passed through unchanged. *)
Theorem native_checked_witness_continuation:
  EVERY (\row. LENGTH row = 8) rows /\
  (!i. i IN witness_support e ==>
    replayed (certified i) (cases i) (candidate i) /\
    vat_wire (common_packet (candidate i) (certified i) (current i) (cases i)) = [1;0]) ==>
  vat_wire (8::LENGTH rows::(FLAT rows ++ compile_source (lower_witness candidate e))) =
    (case denote_witness rows (checked_binding replayed current certified cases candidate) e of
       NONE => [0] | SOME n => [1;n])
Proof
  simp[wire_common_witness] >> strip_tac >>
  qabbrev_tac `lookup = checked_binding replayed current certified cases candidate` >>
  `!i. i IN witness_support e ==> lookup i = SOME (candidate i)`
    by (rw[Abbr`lookup`,checked_binding_def] >> metis_tac[]) >>
  `!i. i IN witness_support e ==> IS_SOME (lookup i)`
    by metis_tac[IS_SOME_DEF] >>
  `lower_witness (\i. THE (lookup i)) e = lower_witness candidate e`
    by (irule lowering_uses_only_named_witnesses >> simp[]) >>
  `denote_witness rows lookup e = interpret rows (lower_witness candidate e)`
    by simp[GSYM witness_lowering_correct,run_bound_def,source_lowering_correct] >>
  simp[resident_wire_source]
QED
