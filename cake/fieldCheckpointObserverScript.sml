Theory fieldCheckpointObserver
Ancestors
  fieldCheckpointReach fieldCheckpointImage fieldRegraftService fieldRegraftWords replyProtocolService
  residentChartService residentChartCallWords
  dependentCoordinateDescent dependentCoordinateProgram dependentCoordinateFiber
  dependentCoordinateReadout dependentCoordinateAuthority dependentCoordinate
  coordinateReadoutCanonical coordinateReadoutService coordinateReadoutWords
  dependentFrame dependentFrameDemand dependentFrameWords residentChartWire
  natFrames openImage list rich_list alist option pair

(* Decode only successful regrafts. The size names the moved prefix; the
   remainder is the complete destination worker response. *)
Definition fco_unpack_def:
  fco_unpack (tag::width::data) =
    (if tag = 40n then take_fields width data else NONE) /\
  fco_unpack _ = NONE
End

Theorem fco_unpack_exact:
  fco_unpack raw = SOME (ys,out) <=> raw = frg_success ys out
Proof
  reverse eq_tac >- simp[frg_success_def,fco_unpack_def,take_fields_append] >>
  Cases_on `raw` >> simp[fco_unpack_def] >>
  Cases_on `t` >> simp[fco_unpack_def,frg_success_def] >>
  rw[] >> imp_res_tac take_fields_sound >> gvs[]
QED

Definition fco_open_def:
  fco_open [] = F /\ fco_open (tag::rest) = (tag = 8n)
End

Triviality fco_open_iff:
  fco_open out <=> ?tail. out = 8::tail
Proof Cases_on `out` >> simp[fco_open_def]
QED

(* Parse the source once. Run the same service and old checkpoint reader
   as the worker. Retain the target archive and cut for the next request. *)
Definition fco_resolve_def:
  fco_resolve raw =
    case frg_parse raw of NONE => NONE |
      SOME (hist,fs,program,a,past,p,flight,b,q,target) =>
      case fco_unpack (frg_serve hist fs program a past p flight b q target) of
        NONE => NONE | SOME (ys,out) =>
          if fco_open out then
            SOME (rp_wire (rp_packet hist [] (rp_archive a past p flight)),
                  ys,out,rp_archive b ys q target,fs)
          else NONE
End

Theorem fco_resolve_exact:
  fco_resolve raw = SOME (old,ys,out,archive,fs) <=>
  fcp_edge raw old ys out archive fs
Proof
  Cases_on `frg_parse raw` >- simp[fco_resolve_def,fcp_edge_def] >>
  PairCases_on `x` >>
  simp[fco_resolve_def,fcp_edge_def,frg_wire_def,frg_wire_with_def,
       AllCaseEqs(),fco_open_iff,fco_unpack_exact] >> metis_tac[]
QED

Definition fco_rows_def:
  fco_rows raw =
    case fco_resolve raw of NONE => [] | SOME (old,ys,out,archive,fs) => [old;ys;out]
End

Definition fco_reply_def:
  fco_reply raw w =
    case fco_resolve raw of NONE => [] | SOME (old,ys,out,archive,fs) =>
      rp_wire (rp_packet fs [w] archive)
End

Theorem fco_reads_edge:
  fcp_edge raw old ys out archive fs ==>
  fco_rows raw = [old;ys;out] /\ fco_reply raw w = rp_wire (rp_packet fs [w] archive)
Proof simp[GSYM fco_resolve_exact,fco_rows_def,fco_reply_def]
QED

(* Candidate addresses name archived runs. A malformed input, a debt on
   either shore or a destination that has already yielded contributes no
   member to the open-checkpoint fiber. *)
Definition fco_roster_def:
  fco_roster ids packet = FILTER (λi. IS_SOME (fco_resolve (packet i))) ids
End

Theorem fco_roster_edge:
  MEM i (fco_roster ids packet) <=>
  MEM i ids /\ ?old ys out archive fs. fcp_edge (packet i) old ys out archive fs
Proof simp[fco_roster_def,MEM_FILTER,IS_SOME_EXISTS,EXISTS_PROD,fco_resolve_exact,CONJ_COMM]
QED

Definition fco_view_def:
  fco_view packet channels names i = dcc_view channels names (fco_rows (packet i))
End

Definition fco_sees_def:
  fco_sees channels names raw v <=>
    fcp_view (λold ys out. dcc_view channels names [old;ys;out]) raw v
End

Theorem fco_sees_exact:
  MEM i ids ==>
  (fco_sees ch names (packet i) v <=>
   MEM i (fco_roster ids packet) /\ v = fco_view packet ch names i)
Proof
  simp[fco_sees_def,fcp_view_def,fco_roster_edge,fco_view_def] >>
  metis_tac[fco_reads_edge]
QED

Definition fco_compile_def:
  fco_compile ids packet ch names want =
    dcc_compile (fco_roster ids packet) (fco_view packet ch names) want
End

(* Both quantifiers range over physical open-checkpoint executions. The
   value is optional: two failures agree, but a failure and a zero differ. *)
Definition fco_uniform_def:
  fco_uniform ids packet ch names (want:'a -> num option) <=>
    !i j v. MEM i ids /\ MEM j ids /\ fco_sees ch names (packet i) v /\
      fco_sees ch names (packet j) v ==> want i = want j
End

Theorem fco_descent:
  fco_uniform ids packet ch names want <=>
  dcc_descends (fco_roster ids packet) (fco_view packet ch names) want
Proof
  simp[fco_uniform_def,dcc_descends_def] >>
  metis_tac[fco_sees_exact,fco_roster_edge]
QED

Theorem fco_resident_reconstruction:
  fco_uniform ids packet ch names want <=>
  !i v. MEM i ids /\ fco_sees ch names (packet i) v ==>
    dcp_eval (fco_compile ids packet ch names want) v = want i
Proof
  simp[fco_descent,dcc_internal_descent,fco_compile_def] >>
  metis_tac[fco_sees_exact,fco_roster_edge]
QED

Triviality fco_observer_on_image:
  (!i v. MEM i ids /\ fco_sees ch names (packet i) v ==> dcp_eval program v = want i) <=>
  (!i. MEM i (fco_roster ids packet) ==>
    dcp_eval program (fco_view packet ch names i) = want i)
Proof metis_tac[fco_sees_exact,fco_roster_edge]
QED

Theorem fco_obstruction:
  (~?program. !i v. MEM i ids /\ fco_sees ch names (packet i) v ==>
    dcp_eval program v = want i) <=>
  ?i j v. MEM i ids /\ MEM j ids /\ fco_sees ch names (packet i) v /\
    fco_sees ch names (packet j) v /\ want i <> want j
Proof
  PURE_REWRITE_TAC [fco_observer_on_image,dcc_exists_iff,GSYM fco_descent,fco_uniform_def] >>
  metis_tac[]
QED

(* A fixed next reply is evaluated at each run's own receiving cut.
   A single differing field (including a missing word) blocks every
   resident reconstruction of that field over a shared view. *)
Theorem fco_next_reply_obstruction:
  MEM i ids /\ MEM j ids /\
  fcp_edge (packet i) old ys out archive fs /\
  fcp_edge (packet j) old' ys' out' archive' fs' /\
  dcc_view ch names [old;ys;out] = dcc_view ch names [old';ys';out'] /\
  oi_fetch (rp_wire (rp_packet fs [w] archive)) col <>
  oi_fetch (rp_wire (rp_packet fs' [w] archive')) col ==>
  ~?program. !k v. MEM k ids /\ fco_sees ch names (packet k) v ==>
    dcp_eval program v = oi_fetch (fco_reply (packet k) w) col
Proof
  strip_tac >>
  `fco_sees ch names (packet i) (dcc_view ch names [old;ys;out])` by
    (simp[fco_sees_def,fcp_view_def] >> metis_tac[]) >>
  `fco_sees ch names (packet j) (dcc_view ch names [old;ys;out])` by
    (simp[fco_sees_def,fcp_view_def] >> metis_tac[]) >>
  metis_tac[fco_reads_edge]
QED

(* Undefined observations contribute no table entry. A genuine zero is
   stored as the numeral zero, separate from an absent observation. *)
Definition fco_table_def:
  fco_table ([]:num list) (project:num -> num option) = [] /\
  fco_table (i::ids) project =
    case project i of NONE => fco_table ids project
    | SOME v => (i,v)::fco_table ids project
End

Theorem fco_table_lookup:
  !ids. ALOOKUP (fco_table ids project) i =
        if MEM i ids then project i else NONE
Proof
  Induct >- simp[fco_table_def] >>
  qx_gen_tac `k` >> Cases_on `project k` >> Cases_on `k = i` >>
  gvs[fco_table_def]
QED

Definition fco_index_def:
  fco_index row ids project = DCPLookup (fco_table ids project) (DCPField row 0)
End

Theorem fco_index_eval:
  MEM i ids /\ oi_fetch context row = SOME (i::rest) ==>
  dcp_eval (fco_index row ids project) context = project i
Proof simp[fco_index_def,dcp_eval_def,oi_fetch_def,fco_table_lookup]
QED

(* Materialize each checkpoint channel as a program over the candidate
   ID at the head of native chart row zero. The chart evaluation keeps
   the original channel's partiality at every represented candidate. *)
Definition fco_channels_def:
  fco_channels ids rows channels =
    MAP (\(name,p). (name,fco_index 0 ids (\i. dcp_eval p (rows i)))) channels
End

Triviality fco_lookup_channels:
  !ch name. ALOOKUP (fco_channels ids rows ch) name =
    OPTION_MAP (\p. fco_index 0 ids (\i. dcp_eval p (rows i))) (ALOOKUP ch name)
Proof
  Induct >- simp[fco_channels_def] >>
  Cases >> fs[fco_channels_def] >> rw[]
QED

Theorem fco_read_channel:
  MEM i ids ==>
  dc_read (dc_context n tape m sel vs history) i (fco_channels ids rows ch) name =
  dc_read rows i ch name
Proof
  strip_tac >> simp[dc_read_def,fco_lookup_channels] >>
  Cases_on `ALOOKUP ch name` >>
  simp[dc_context_def,fco_index_def,dcp_eval_def,oi_fetch_def,fco_table_lookup]
QED

Theorem fco_candidate_image:
  dc_candidates (dc_context n tape m sel vs history) ids (fco_channels ids rows ch) obs =
  dc_candidates rows ids ch obs
Proof
  simp[dc_candidates_def,FILTER_EQ] >> rpt strip_tac >>
  simp[fco_read_channel]
QED

Theorem fco_channel_names[simp]:
  MAP FST (fco_channels ids rows ch) = MAP FST ch
Proof
  Induct_on `ch` >- simp[fco_channels_def] >>
  Cases >> fs[fco_channels_def]
QED

Theorem fco_chart_ok[simp]:
  dc_chart_ok domain (fco_channels ids rows ch) obs <=> dc_chart_ok domain ch obs
Proof simp[dc_chart_ok_def]
QED

Triviality fco_split_congr:
  (!i. MEM i live ==> dcp_eval p (ctx i) = dcp_eval q (rows i)) ==>
  (dc_splits ctx live p <=> dc_splits rows live q)
Proof simp[dc_splits_exact] >> metis_tac[]
QED

Triviality fco_discriminator_map:
  (!p. dc_splits ctx live (adapt p) = dc_splits rows live p) ==>
  !chs. dc_discriminators ctx live (MAP (\(key,p). (key,adapt p)) chs) obs =
        dc_discriminators rows live chs obs
Proof
  strip_tac >> Induct >- simp[dc_discriminators_def] >>
  Cases >> simp[dc_discriminators_def] >> rw[] >> fs[dc_discriminators_def]
QED

Theorem fco_discriminators:
  EVERY (\i. MEM i ids) live ==>
  dc_discriminators (dc_context n tape m sel vs history) live
    (fco_channels ids rows channels) obs = dc_discriminators rows live channels obs
Proof
  strip_tac >> simp[fco_channels_def] >>
  irule (SIMP_RULE (srw_ss()) [] (Q.INST
    [`adapt` |-> `(λp. fco_index 0 ids (λi. dcp_eval p (rows i)))`] fco_discriminator_map)) >>
  gen_tac >> irule fco_split_congr >> rpt strip_tac >> fs[EVERY_MEM] >>
  simp[dc_context_def,fco_index_def,dcp_eval_def,oi_fetch_def,fco_table_lookup]
QED

Triviality fco_scan_on_candidates:
  !xs x v. (!y. MEM y xs ==> p y = q y) ==>
  dck_scan p x v xs = dck_scan q x v xs
Proof Induct >> simp[dck_scan_def] >> rw[] >> metis_tac[]
QED

Triviality fco_classify_on_candidates:
  (!x. MEM x xs ==> p x = q x) ==> dck_classify p xs = dck_classify q xs
Proof Cases_on `xs` >> simp[dck_classify_def] >> rw[] >> metis_tac[fco_scan_on_candidates]
QED

(* Observer adequacy is needed only after declaration and authority checks.
   The label may be NONE, even on every member of a nonempty fiber. *)
Theorem fco_labelled_packet:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let img = dc_image scope roster channels history
        (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      ctx = dc_context n wit m sel vs history;
      respond = dck_respond fs n wit m sel old fresh ds ss vs s pre post l r w B;
      valid = (channels <> [] /\ dc_chart_ok roster channels obs /\
               df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1]);
      missing = df_missing fs (dc_observation_facts img obs) in
  (valid /\ missing = [] ==>
     !x. MEM x roster ==> dcp_eval k (respond x :: ctx x) = Y x) ==>
  dck_wire (dck_packet k obs fs img) =
    (if ~valid then [0] else if missing <> [] then df_facts_report missing
     else dck_result_words (dck_classify Y (dc_candidates ctx roster channels obs)))
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  asm_simp_tac bool_ss [SIMP_RULE (srw_ss()) [LET_THM] dck_wire_packet] >>
  qabbrev_tac `img = dc_image scope roster channels history
       (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B)` >>
  Cases_on `channels = []` >> simp[dck_call_def,dck_read_def,dck_gate_def,LET_THM] >>
  Cases_on `dc_chart_ok roster channels obs` >> simp[] >>
  Cases_on `df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1]` >>
  simp[] >> Cases_on `df_missing fs (dc_observation_facts img obs) = []` >>
  simp[NULL_EQ] >> strip_tac >> irule fco_classify_on_candidates >>
  simp[dc_candidate_exact,dck_signature_def]
QED
Triviality fco_classify_split:
  (?x v y w. dck_classify Y xs = DCKClash x v y w) <=>
  ?x y. MEM x xs /\ MEM y xs /\ Y x <> Y y
Proof
  Cases_on `dck_classify Y xs` >> simp[] >>
  gvs[dck_empty_iff,dck_common_iff,dck_clash_iff] >> metis_tac[MEM,MEM_APPEND]
QED

(* Use precisely the candidate relation supplied by the checkpoint image.
   An empty view makes universal predicates vacuous but cannot yield a
   witnessed common label. A clash reports a pair in the same true fiber. *)
Theorem fco_labelled_classification:
  (!x. MEM x xs <=> R x view) ==>
  (dck_classify Y xs = DCKEmpty <=> ~fci_image R view) /\
  (!v. dck_classify Y xs = DCKCommon v <=>
       fci_positive R (\x. Y x = v) view) /\
  ((?x v y w. dck_classify Y xs = DCKClash x v y w) <=>
   ?x y. R x view /\ R y view /\ Y x <> Y y)
Proof
  simp[dck_empty_iff,dck_common_iff,fco_classify_split,fci_image_def,
       fci_positive_def,fci_must_def] >>
  metis_tac[NOT_NULL_MEM,NULL_EQ,fci_image_def]
QED

Triviality fco_channels_nil[simp]:
  fco_channels ids rows ch = [] <=> ch = []
Proof simp[fco_channels_def]
QED

(* A native response precedes the pending context in a 35 continuation.
   Its status and length may vary across receiving cuts. The candidate
   address therefore belongs to row one regardless of the response. *)
Theorem fco_continuation:
  MEM i ids ==>
  dcp_eval (fco_index 1 ids want)
    (reply :: dc_context n tape m sel vs history i) = want i
Proof
  pure_rewrite_tac[fco_index_def,dcp_eval_def,dc_context_def] >>
  once_rewrite_tac[arithmeticTheory.ONE] >> pure_rewrite_tac[oi_fetch_def] >>
  simp[oi_fetch_def,fco_table_lookup]
QED

(* Compile checkpoint channels at row zero and the requested partial
   observation at row one. The owner supplies a valid frame and ordinary
   coordinate measurements bound to this compiled image. *)
val indexed_readout =
  Q.INST [
    `roster` |-> `fco_roster ids packet`,
    `rows` |-> `λi. fco_rows (packet i)`]
  (SIMP_RULE (srw_ss()) [LET_THM,fco_continuation,fco_candidate_image]
    (Q.INST [`k` |-> `fco_index 1 roster Y`,
             `channels` |-> `fco_channels roster rows ch`]
            fco_labelled_packet))

Theorem fco_checkpoint_readout:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let roster = fco_roster ids packet;
      rows = (λi. fco_rows (packet i));
      img = dc_image scope roster (fco_channels roster rows ch) history
        (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      missing = df_missing fs (dc_observation_facts img obs)
  in dck_wire (dck_packet (fco_index 1 roster Y) obs fs img) =
       if ch = [] \/ ~dc_chart_ok roster ch obs \/
          df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B <> [1]
       then [0] else if missing <> [] then df_facts_report missing
       else dck_result_words (dck_classify Y (dc_candidates rows roster ch obs))
Proof strip_tac >> simp[LET_THM,indexed_readout] >> metis_tac[]
QED

(* Positive measurements select exactly the real open runs with these
   named readings. Absent channels cannot witness a submitted number. *)
Theorem fco_checkpoint_fiber:
  MEM i (dc_candidates (λx. fco_rows (packet x)) (fco_roster ids packet) ch obs) <=>
  MEM i ids /\ fco_sees ch (MAP FST obs) (packet i) (MAP (λ(k,v). [k;v]) obs)
Proof
  simp[dcc_inverse_image] >>
  metis_tac[fco_sees_exact,fco_view_def,fco_roster_edge]
QED

(* Opcode 34 can ask for more measurements when even the candidate IDs
   remain ambiguous. Its suggested channels, including their order, come
   from the same partial checkpoint programs the owner authored. *)
Theorem fco_checkpoint_ambiguity:
  m <= 2 /\ LENGTH wit = n + 6 ==>
  let roster = fco_roster ids packet;
      rows = (λi. fco_rows (packet i));
      chart = fco_channels roster rows ch;
      img = dc_image scope roster chart history
        (df_frame n wit m sel old fresh ds ss vs s pre post l r w 0 B);
      xs = dc_candidates rows roster ch obs;
      missing = df_missing fs (dc_observation_facts img obs)
  in ch <> [] /\ dc_chart_ok roster ch obs /\
     df_prepare 3 n wit m sel old fresh ds ss vs s pre post l r w B = [1] /\
     xs = x::y::rest ==>
     dc_wire (dc_return_packet obs fs img) =
       if NULL missing then dc_ambiguous xs (dc_discriminators rows xs ch obs)
       else df_facts_report missing
Proof
  simp_tac bool_ss [LET_THM] >> rpt strip_tac >>
  `EVERY (λi. MEM i (fco_roster ids packet)) (x::y::rest)` by
    (qpat_assum `dc_candidates _ _ _ _ = _` (SUBST1_TAC o SYM) >>
     simp[EVERY_MEM,dc_candidate_exact]) >>
  fs[dc_chart_ok_def] >>
  simp[dc_wire_def,SIMP_RULE (srw_ss()) [LET_THM] dc_wire_return,
       dc_serve_def,dc_chart_ok_def,dc_answer_def,LET_THM,NULL_EQ,
       fco_candidate_image,fco_discriminators]
QED
