Theory witnessScope
Ancestors
  witnessFrames natFrames list pair option

(* Counted frames make both source recoverability and boundary preservation
   explicit. In particular, a change to the alternatives accepted by an
   event is visible even if the member IDs and the requested witness agree. *)
Definition field_frame_def:
  field_frame (fields:num list) rest = LENGTH fields :: (fields ++ rest)
End

Definition rank_frame_def:
  rank_frame ranks rest = LENGTH ranks :: (pack_pairs ranks ++ rest)
End

Definition case_frame_def:
  case_frame rows rest = LENGTH rows :: (pack_cases rows ++ rest)
End

Theorem field_frame_exact:
  field_frame a t = field_frame b u <=> a = b /\ t = u
Proof
  simp[field_frame_def] >> metis_tac[take_fields_append,PAIR_EQ,SOME_11]
QED

Theorem rank_frame_exact:
  rank_frame a t = rank_frame b u <=> a = b /\ t = u
Proof
  simp[rank_frame_def] >> metis_tac[take_pairs_pack,PAIR_EQ,SOME_11]
QED

Theorem case_frame_exact:
  case_frame a t = case_frame b u <=> a = b /\ t = u
Proof
  simp[case_frame_def] >> metis_tac[take_cases_pack,PAIR_EQ,SOME_11]
QED

(* These fields and their order agree with the resident's v1 finite scope.
   The immutable history root identifies the complete catalog. The grading
   distinguishes clocks selecting the same cut but different classes. *)
Definition cut_scope_def:
  cut_scope world branch anchor history grp level leaf any ranks cut members =
    1n :: world :: branch :: anchor :: history :: grp :: level :: leaf :: any ::
      rank_frame ranks (field_frame cut (field_frame members []))
End

Theorem cut_scope_injective:
  (cut_scope world branch anchor history grp level leaf any ranks cut members =
   cut_scope w b a h g l f q rs c ms) <=>
  world = w /\ branch = b /\ anchor = a /\ history = h /\ grp = g /\
  level = l /\ leaf = f /\ any = q /\ ranks = rs /\ cut = c /\ members = ms
Proof
  simp[cut_scope_def,rank_frame_exact,field_frame_exact]
QED

Definition scope_words_def:
  scope_words scope cases = field_frame scope (case_frame cases [])
End

Theorem scope_words_packet:
  scope_words scope cases = LENGTH scope :: (scope ++ (LENGTH cases :: pack_cases cases))
Proof
  simp[scope_words_def,field_frame_def,case_frame_def]
QED

Theorem scope_words_injective:
  scope_words scope cases = scope_words scope' cases' <=>
  scope = scope' /\ cases = cases'
Proof
  simp[scope_words_def,field_frame_exact,case_frame_exact]
QED
