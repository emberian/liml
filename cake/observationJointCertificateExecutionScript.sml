Theory observationJointCertificateExecution
Ancestors observationJointController observationJointCounterplay observationJointDialogue
          interactionResidentCoreTranslation std_prelude ml_translator exportEncoding
          list alist option pair arithmetic
Libs preamble ml_translatorLib

(* The owner obtains the two reading vectors at the pinned old/new positions.
   Each public control stores the two evaluated stop bodies and its permitted
   axis edges. An edge has a default successor and reply-specific overrides. *)
Datatype:
  ojt_image = OJTImage (num list) (num list)
    ((num # num # (num # num # (num # num) list) list) list) num
End
Datatype:
  ojt_proof = OJTClosed (num list) |
    OJTStop ((num # num) list) num num num |
    OJTAxis ((num # num) list) num num num num
End

Definition ojt_row_def:
  ojt_row rows c = case oEL c rows of NONE => (0n,0n,[]) | SOME row => row
End
Definition ojt_edges_def:
  ojt_edges rows c = SND (SND (ojt_row rows c))
End
Definition ojt_menu_def:
  ojt_menu rows c = MAP FST (ojt_edges rows c)
End
Definition ojt_delta_def:
  ojt_delta rows c q r = case ALOOKUP (ojt_edges rows c) q of
     NONE => 0n | SOME (d,overrides) => (case ALOOKUP overrides r of NONE => d | SOME target => target)
End
Definition ojt_before_def:
  ojt_before rows c = FST (ojt_row rows c)
End
Definition ojt_after_def:
  ojt_after rows c = FST (SND (ojt_row rows c))
End
Definition ojt_read_def:
  ojt_read xs (c:num) q = case oEL q xs of NONE => 0n | SOME value => value
End

(* Zero is an ordinary reading. Only well-indexed axes reach the default of
   ojt_read. The host's uint64 ingress check precedes this natural-word API. *)
Definition ojt_ok_def:
  ojt_ok old fresh rows start <=>
    LENGTH old = LENGTH fresh /\ start < LENGTH rows /\
    EVERY (λ(row:num # num # (num # num # (num # num) list) list).
      let es = SND (SND row) in
      ALL_DISTINCT (MAP FST es) /\
      EVERY (λ(q,d,ks). q < LENGTH old /\ d < LENGTH rows /\
        ALL_DISTINCT (MAP FST ks) /\ EVERY (λr. SND r < LENGTH rows) ks) es) rows
End

Definition ojt_closed_def:
  ojt_closed old fresh rows start states <=>
    ALL_DISTINCT states /\ EVERY (λc. c < LENGTH rows) states /\
    ojs_cert (ojt_menu rows) (ojt_delta rows) (ojt_read old) (ojt_before rows)
             (ojt_read fresh) (ojt_after rows) start states
End

Definition ojt_counter_def:
  ojt_counter old fresh rows start tape terminal clash <=>
    FOLDL (λc (q,r). ojt_delta rows c q r) start tape = terminal /\
    ojx_check (ojt_menu rows) (ojt_delta rows) (ojt_read old) (ojt_before rows)
              (ojt_read fresh) (ojt_after rows) start tape clash
End

Definition ojt_check_def:
  ojt_check (OJTImage old fresh rows start,proof) =
   (ojt_ok old fresh rows start /\
    case proof of
       OJTClosed states => ojt_closed old fresh rows start states
     | OJTStop tape c u v => ojt_counter old fresh rows start tape c (OJXReturn u v)
     | OJTAxis tape c q u v => ojt_counter old fresh rows start tape c (OJXAnswer q u v))
End

val _ = translation_extends "interactionResidentCoreTranslation";
val _ = use_full_type_names := false;
val _ = List.app (ignore o translate) [listTheory.FOLDL,ojt_row_def,ojt_edges_def,
  ojt_menu_def,ojt_delta_def,ojt_before_def,ojt_after_def,ojt_read_def,ojt_ok_def,
  REWRITE_RULE[ml_translatorTheory.MEMBER_INTRO] (SPEC_ALL ojs_cert_def),
  REWRITE_RULE[ml_translatorTheory.MEMBER_INTRO] ojx_at_def,
  REWRITE_RULE[ml_translatorTheory.MEMBER_INTRO] ojx_check_def,
  ojt_closed_def,ojt_counter_def];

val _ = next_ml_names := ["ojt_check"];
val ojt_cert = translate ojt_check_def;
val _ = if null (hyp ojt_cert) andalso aconv (concl ojt_cert)
    “(PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE --> BOOL) ojt_check ojt_check_v”
  then () else raise Fail "clock certificate checker acquired a calling precondition";

Theorem ojt_returns:
  AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE packet)
             ojt_check_v (BOOL (ojt_check packet))
Proof simp[BETA_RULE (REWRITE_RULE [Arrow_def] ojt_cert)]
QED

val ojt_num_rep = CONJUNCT1 IsTypeRep_NUM_BOOL;
fun ojt_list_rep v = MATCH_MP IsTypeRep_LIST v;
fun ojt_pair_rep a b = MATCH_MP IsTypeRep_PAIR (CONJ a b);
val ojt_pairs_rep = ojt_list_rep (ojt_pair_rep ojt_num_rep ojt_num_rep);
val ojt_nat_pair = ojt_pair_rep ojt_num_rep;
val ojt_rows_rep = ojt_list_rep
  (ojt_nat_pair (ojt_nat_pair (ojt_list_rep (ojt_nat_pair (ojt_nat_pair ojt_pairs_rep)))));
val ojt_reps = map (REWRITE_RULE [IsTypeRep_def])
  [ojt_num_rep,ojt_list_rep ojt_num_rep,ojt_pairs_rep,ojt_rows_rep];

Triviality ojt_packet_value:
  !packet. ?v. PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE packet v
Proof
  Cases >> Cases_on `q` >> Cases_on `r` >>
  simp[PAIR_TYPE_def,theorem "OJT_IMAGE_TYPE_def",theorem "OJT_PROOF_TYPE_def",PULL_EXISTS] >>
  metis_tac ojt_reps
QED

Triviality ojt_shared_return:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?w. Q w /\ R w
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Theorem ojt_execution:
  AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE packet) ojt_check_v (BOOL b) <=>
  ojt_check packet = b
Proof
  reverse eq_tac >- (strip_tac >> gvs[ojt_returns]) >> strip_tac >>
  `?w. BOOL b w /\ BOOL (ojt_check packet) w`
    by metis_tac[ojt_packet_value,ojt_returns,ojt_shared_return] >>
  gvs[BOOL_def]
QED

Definition ojt_all_def:
  ojt_all old fresh rows start <=>
   !asks. ojd_play asks (ojt_menu rows o ojs_pc (ojt_delta rows) start)
            (ojt_read old o ojs_pc (ojt_delta rows) start) (ojt_before rows o ojs_pc (ojt_delta rows) start) [] =
          ojd_play asks (ojt_menu rows o ojs_pc (ojt_delta rows) start)
            (ojt_read fresh o ojs_pc (ojt_delta rows) start) (ojt_after rows o ojs_pc (ojt_delta rows) start) []
End

Triviality ojt_depths:
  ojt_all old fresh rows start <=>
  !n. ojs_safe n (ojt_menu rows) (ojt_delta rows) (ojt_read old) (ojt_before rows)
         (ojt_read fresh) (ojt_after rows) start
Proof
  `(!n. ojs_safe n (ojt_menu rows) (ojt_delta rows) (ojt_read old) (ojt_before rows)
         (ojt_read fresh) (ojt_after rows) start) <=>
   !n. ojd_same n (ojt_menu rows o ojs_pc (ojt_delta rows) start)
            (ojt_read old o ojs_pc (ojt_delta rows) start) (ojt_before rows o ojs_pc (ojt_delta rows) start)
            (ojt_read fresh o ojs_pc (ojt_delta rows) start) (ojt_after rows o ojs_pc (ojt_delta rows) start) []`
    by simp[ojs_specialization,ojs_pc_def] >>
  pop_assum SUBST1_TAC >> simp[ojt_all_def,ojd_all_continuations] >> metis_tac[LESS_EQ_REFL]
QED

(* Every caller can choose its next question using the entire previous
   transcript and can stop at any prefix. The observed return is included. *)
Theorem ojt_verified_closed:
  AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
    (OJTImage old fresh rows start,OJTClosed states)) ojt_check_v (BOOL T) ==>
    ojt_all old fresh rows start
Proof
  simp[ojt_execution,ojt_check_def,ojt_closed_def,ojt_depths] >>
  strip_tac >> `MEM start states` by fs[ojs_cert_def] >> metis_tac[ojs_cert_sound]
QED

Theorem ojt_verified_counterplay:
  (AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
    (OJTImage old fresh rows start,OJTStop tape c u v)) ojt_check_v (BOOL T) \/
   AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
    (OJTImage old fresh rows start,OJTAxis tape c q u v)) ojt_check_v (BOOL T)) ==>
    ~ojt_all old fresh rows start
Proof
  simp[ojt_execution,ojt_check_def,ojt_counter_def,ojt_depths] >>
  metis_tac[ojx_preserve]
QED

(* A validated numerical program always has a bounded successor, including
   on cycles. The two proof formats are jointly complete on this domain. *)
Triviality ojt_bounded:
  ojt_ok old fresh rows start /\ c < LENGTH rows ==>
    ojt_delta rows c q r < LENGTH rows
Proof
  strip_tac >>
  `MEM (EL c rows) rows` by simp[EL_MEM] >>
  fs[ojt_ok_def,EVERY_MEM,LET_THM] >>
  qpat_x_assum `!row. MEM row rows ==> _` (qspec_then `EL c rows` mp_tac) >>
  simp[] >> strip_tac >>
  simp[ojt_delta_def,ojt_edges_def,ojt_row_def,oEL_THM] >>
  Cases_on `ALOOKUP (SND (SND (EL c rows))) q` >> simp[] >>
  PairCases_on `x` >> simp[] >>
  drule ALOOKUP_MEM >> strip_tac >>
  qpat_x_assum `!e. MEM e (SND (SND (EL c rows))) ==> _` (qspec_then `(q,x0,x1)` mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `ALOOKUP x1 r` >> simp[] >> drule ALOOKUP_MEM >> metis_tac[SND]
QED

Theorem ojt_closed_complete:
  ojt_ok old fresh rows start ==>
   ((?states. AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
       (OJTImage old fresh rows start,OJTClosed states)) ojt_check_v (BOOL T)) <=>
    ojt_all old fresh rows start)
Proof
  strip_tac >> eq_tac >- metis_tac[ojt_verified_closed] >>
  simp[ojt_execution,ojt_check_def,ojt_closed_def,ojt_depths] >> strip_tac >>
  qexists_tac
    `FILTER (λc. !n. ojs_safe n (ojt_menu rows) (ojt_delta rows) (ojt_read old)
               (ojt_before rows) (ojt_read fresh) (ojt_after rows) c) (GENLIST I (LENGTH rows))` >>
  `start < LENGTH rows` by fs[ojt_ok_def] >>
  simp[FILTER_ALL_DISTINCT,ALL_DISTINCT_GENLIST,ojs_cert_def,MEM_FILTER,MEM_GENLIST,EVERY_MEM] >>
  qx_gen_tac `c` >> strip_tac >>
  qpat_x_assum `!n. ojs_safe n _ _ _ _ _ _ c` (strip_assume_tac o MATCH_MP ojs_forever) >>
  simp[] >> metis_tac[ojt_bounded]
QED

Theorem ojt_counter_complete:
  ojt_ok old fresh rows start ==>
  ((?tape c u v. AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
     (OJTImage old fresh rows start,OJTStop tape c u v)) ojt_check_v (BOOL T)) \/
   (?tape c q u v. AppReturns (PAIR_TYPE OJT_IMAGE_TYPE OJT_PROOF_TYPE
     (OJTImage old fresh rows start,OJTAxis tape c q u v)) ojt_check_v (BOOL T)) <=>
    ~ojt_all old fresh rows start)
Proof
  strip_tac >> eq_tac >- metis_tac[ojt_verified_counterplay] >>
  simp[ojt_depths,ojt_execution,ojt_check_def,ojt_counter_def] >>
  strip_tac >> drule ojx_obstruction >> strip_tac >> Cases_on `clash` >> metis_tac[]
QED

val ojt_prog = get_ml_prog_state () |> ml_progLib.clean_state |> ml_progLib.remove_snocs;
Definition ojt_ast_def:
  ojt_ast = ^(ml_progLib.get_prog ojt_prog)
End
Theorem ojt_declarations =
  ml_progLib.get_Decls_thm ojt_prog |> PURE_REWRITE_RULE [GSYM ojt_ast_def]
val ojt_env = List.nth (snd (strip_comb (concl ojt_declarations)),3);
Theorem ojt_lookup = ml_progLib.nsLookup_conv “nsLookup ^ojt_env.v (Short «ojt_check»)”

Theorem ojt_parse_roundtrip =
  Q.INST [`ds` |-> `ojt_ast`] exportEncodingTheory.serialize_kernel_roundtrip
