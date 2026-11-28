Theory scopedStrategyQueries
Ancestors scopedOperationProgram residentSource residentExpr alist list option pair numpair arithmetic

(* The declaration list resolves precisely the lexical slots used by this
   program. The ordinal identifies the candidate across the election. *)
Datatype:
  ssq_query = SSQCovers | SSQCaseAt | SSQAlternative | SSQProofWord | SSQOriginWord
End
Datatype:
  ssq_view = SSQView ((num # num list) list) (num list) (num list)
End
Datatype:
  ssq_entry = SSQEntry num ssq_query num num
End
Definition ssq_dom_def:
  ssq_dom SSQAlternative = SOPair SONat SONat /\
  ssq_dom SSQCovers = SONat /\ ssq_dom SSQCaseAt = SONat /\
  ssq_dom SSQProofWord = SONat /\ ssq_dom SSQOriginWord = SONat
End
Definition ssq_cod_def:
  ssq_cod SSQCovers = SOBool /\
  ssq_cod SSQCaseAt = SOPair SOBool SONat /\
  ssq_cod SSQAlternative = SOPair SOBool SONat /\
  ssq_cod SSQProofWord = SOPair SOBool SONat /\
  ssq_cod SSQOriginWord = SOPair SOBool SONat
End
Definition ssq_tag_def:
  ssq_tag NONE = npair 0 0 /\ ssq_tag (SOME n) = npair 1 n
End
(* A digest is archived as 32 octets. The optional natural represents those
   octets in big-endian order, including any leading zero octets. *)
Definition ssq_words_def:
  ssq_words NONE = [] /\
  ssq_words (SOME digest) =
    GENLIST (λi. (digest DIV (2 ** (64 * (3-i)))) MOD (2 ** 64)) 4
End
Definition ssq_word_def:
  ssq_word words i = if i < 4 then oEL i words else NONE
End
Definition ssq_answer_def:
  ssq_answer (SSQView rows proof origin) SSQCovers label =
    (if MEM label (MAP FST rows) then 1 else 0) /\
  ssq_answer (SSQView rows proof origin) SSQCaseAt i =
    ssq_tag (OPTION_MAP FST (oEL i rows)) /\
  ssq_answer (SSQView rows proof origin) SSQAlternative arg =
    ssq_tag (OPTION_BIND (ALOOKUP rows (nfst arg)) (oEL (nsnd arg))) /\
  ssq_answer (SSQView rows proof origin) SSQProofWord i = ssq_tag (ssq_word proof i) /\
  ssq_answer (SSQView rows proof origin) SSQOriginWord i = ssq_tag (ssq_word origin i)
End
Theorem ssq_tag_present[simp]:
  (ssq_tag x = npair 1 n <=> x = SOME n) /\
  (ssq_tag x = npair 0 0 <=> x = NONE)
Proof Cases_on `x` >> simp[ssq_tag_def]
QED
Theorem ssq_case_exact:
  ssq_answer (SSQView rows proof origin) SSQCaseAt i = npair 1 label <=>
  i < LENGTH rows /\ label = FST (EL i rows)
Proof simp[ssq_answer_def,OPTION_MAP_EQ_SOME,oEL_EQ_EL] >> metis_tac[]
QED
Theorem ssq_alternative_exact:
  ssq_answer (SSQView rows proof origin) SSQAlternative (npair label i) = npair 1 v <=>
  ?alts. ALOOKUP rows label = SOME alts /\ i < LENGTH alts /\ EL i alts = v
Proof simp[ssq_answer_def,OPTION_BIND_SOME,oEL_EQ_EL] >> metis_tac[]
QED
Theorem ssq_digest_lookup:
  ssq_word (ssq_words digest) i =
    if i < 4 then OPTION_MAP (λd. (d DIV (2 ** (64 * (3-i)))) MOD (2 ** 64)) digest
    else NONE
Proof Cases_on `digest` >> Cases_on `i < 4` >>
  simp[ssq_words_def,ssq_word_def,oEL_THM,EL_GENLIST] >>
  `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> gvs[]
QED
Triviality ssq_tag_typed:
  so_value (SOPair SOBool SONat) (ssq_tag x)
Proof Cases_on `x` >> simp[ssq_tag_def,so_value_def]
QED
Theorem ssq_answer_typed:
  so_value (ssq_cod q) (ssq_answer view q arg)
Proof Cases_on `q` >> Cases_on `view` >>
  simp[ssq_cod_def,ssq_answer_def,ssq_tag_typed,so_value_def] >>
  rw[] >> simp[]
QED

Datatype:
  ssq_status = SSQFault | SSQGrade bool num |
    SSQAwait ssq_entry (num list) (num list list) so_program
End
Definition ssq_observe_def:
  ssq_observe aliases view owner SOFault = SSQFault /\
  ssq_observe aliases view owner (SOValue A n) =
    (if A = SOPair SOBool SONat /\ nfst n <= 1 then SSQGrade (nfst n = 1) (nsnd n)
     else SSQFault) /\
  ssq_observe aliases view owner (SORequest slot A B arg saved ev tail) =
    (case oEL slot aliases of NONE => SSQFault | SOME q =>
       if A = ssq_dom q /\ B = ssq_cod q then
         SSQAwait (SSQEntry owner q arg (ssq_answer view q arg)) saved ev tail
       else SSQFault)
End
Theorem ssq_grade_exact:
  ssq_observe aliases view owner result = SSQGrade eligible priority <=>
  result = SOValue (SOPair SOBool SONat) (npair (if eligible then 1 else 0) priority)
Proof
  Cases_on `result` >> simp[ssq_observe_def]
  >- (mp_tac (Q.SPEC `n` npair_cases) >> strip_tac >> gvs[] >>
      Cases_on `eligible` >> rw[] >> gvs[] >> decide_tac) >>
  BasicProvers.every_case_tac >> simp[]
QED
Theorem ssq_request_exact:
  ssq_observe aliases view owner result = SSQAwait e saved ev tail <=>
  ?slot q arg. oEL slot aliases = SOME q /\
     result = SORequest slot (ssq_dom q) (ssq_cod q) arg saved ev tail /\
     e = SSQEntry owner q arg (ssq_answer view q arg)
Proof Cases_on `result` >> simp[ssq_observe_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Definition ssq_reply_def:
  ssq_reply (SSQEntry ordinal q arg v) = (v,[]:num list list)
End
Definition ssq_advance_def:
  ssq_advance aliases view owner (SSQEntry ord q arg v) saved ev tail =
    ssq_observe aliases view owner
      (so_run (saved ++ so_leaves (ssq_cod q) v) ev []
              (so_capture 0 (LENGTH ev) 0 tail))
End
Theorem ssq_resume_exact:
  ssq_observe aliases view owner (so_run cells rows past p) = SSQAwait e saved ev tail ==>
  ssq_advance aliases view owner e saved ev tail =
  ssq_observe aliases view owner (so_run cells rows (past ++ [ssq_reply e]) p)
Proof
  simp[ssq_request_exact] >> rpt strip_tac >> gvs[ssq_advance_def,ssq_reply_def] >>
  fs[so_run_def] >> drule so_resume_request >>
  disch_then (qspecl_then [`ssq_answer view q arg`,`[]`,`[]`] mp_tac) >>
  simp[ssq_answer_typed]
QED

(* NONE rejects the transcript. A checked trace can still suspend or fault.
   An accepted reply adds precisely its typed leaves and an empty row segment. *)
Definition ssq_replay_def:
  ssq_replay aliases view owner [] st = SOME st /\
  ssq_replay aliases view owner (entry::rest) st =
    (case st of SSQAwait e saved ev tail =>
       if entry = e then ssq_replay aliases view owner rest
         (ssq_advance aliases view owner e saved ev tail) else NONE
     | _ => NONE)
End
Definition ssq_inspect_def:
  ssq_inspect aliases view owner cells p history =
    ssq_replay aliases view owner history
      (ssq_observe aliases view owner (so_run cells [] [] p))
End
Theorem ssq_replay_append:
  !prefix st. ssq_replay aliases view owner (prefix ++ suffix) st =
    OPTION_BIND (ssq_replay aliases view owner prefix st)
                (ssq_replay aliases view owner suffix)
Proof Induct >> simp[ssq_replay_def] >> rpt gen_tac >> Cases_on `st` >>
  simp[ssq_replay_def] >> rw[]
QED
Theorem ssq_inspect_extend:
  ssq_inspect aliases view owner cells p (prefix ++ [entry]) =
    case ssq_inspect aliases view owner cells p prefix of
      SOME (SSQAwait e saved ev tail) =>
        if entry = e then SOME (ssq_advance aliases view owner e saved ev tail) else NONE
    | _ => NONE
Proof
  simp[ssq_inspect_def,ssq_replay_append] >>
  BasicProvers.every_case_tac >> gvs[ssq_replay_def]
QED
Theorem ssq_replay_source:
  !entries past st.
    ssq_replay aliases view owner entries
       (ssq_observe aliases view owner (so_run cells rows past p)) = SOME st ==>
    st = ssq_observe aliases view owner
         (so_run cells rows (past ++ MAP ssq_reply entries) p)
Proof
  Induct >> simp[ssq_replay_def] >> rpt gen_tac >>
  Cases_on `ssq_observe aliases view owner (so_run cells rows past p)` >>
  simp[ssq_replay_def] >> rw[] >>
  drule ssq_resume_exact >> strip_tac >> gvs[] >>
  first_x_assum drule >> pure_rewrite_tac[GSYM APPEND_ASSOC,APPEND] >> simp[]
QED
Theorem ssq_inspected_source:
  ssq_inspect aliases view owner cells p history = SOME st ==>
  st = ssq_observe aliases view owner (so_run cells [] (MAP ssq_reply history) p)
Proof simp[ssq_inspect_def] >> metis_tac[ssq_replay_source,APPEND]
QED
Theorem ssq_inspected_grade:
  ssq_inspect aliases view owner cells p history = SOME (SSQGrade b k) ==>
  so_run cells [] (MAP ssq_reply history) p =
    SOValue (SOPair SOBool SONat) (npair (if b then 1 else 0) k)
Proof metis_tac[ssq_inspected_source,ssq_grade_exact]
QED

(* Fuel counts replies, so a zero-budget cursor still exposes its next actual
   request or terminal grade. The returned journal contains the consumed
   records only. *)
Definition ssq_drive_def:
  ssq_drive 0 aliases view owner st = ([],st) /\
  ssq_drive (SUC fuel) aliases view owner SSQFault = ([],SSQFault) /\
  ssq_drive (SUC fuel) aliases view owner (SSQGrade b k) = ([],SSQGrade b k) /\
  ssq_drive (SUC fuel) aliases view owner (SSQAwait e saved ev tail) =
    (let (rest,out) = ssq_drive fuel aliases view owner
         (ssq_advance aliases view owner e saved ev tail)
     in (e::rest,out))
End
Theorem ssq_drive_replays:
  !fuel st trace out.
    ssq_drive fuel aliases view owner st = (trace,out) ==>
    ssq_replay aliases view owner trace st = SOME out
Proof
  Induct >> simp[ssq_drive_def,ssq_replay_def] >> rpt gen_tac >> Cases_on `st` >>
  simp[ssq_drive_def,ssq_replay_def,UNCURRY,LET_THM] >> rw[] >> simp[ssq_replay_def] >>
  metis_tac[PAIR]
QED

Definition ssq_budget_def:
  ssq_budget SSQFault = 0 /\ ssq_budget (SSQGrade b k) = 0 /\
  ssq_budget (SSQAwait e saved ev tail) = SUC (so_depth tail)
End
Triviality ssq_source_tail:
  !p cells rows slot A B arg saved ev tail.
    so_run cells rows [] p = SORequest slot A B arg saved ev tail ==>
    so_depth tail < so_depth p
Proof
  Induct >> simp[so_run_def,so_run_with_def,so_depth_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> gvs[] >> strip_tac >> fs[so_run_def] >> res_tac >> decide_tac
QED
Theorem ssq_source_budget:
  ssq_budget (ssq_observe aliases view owner (so_run cells rows [] p)) <= so_depth p
Proof
  Cases_on `ssq_observe aliases view owner (so_run cells rows [] p)` >>
  simp[ssq_budget_def] >> fs[ssq_request_exact] >>
  metis_tac[ssq_source_tail,LESS_EQ]
QED
Triviality ssq_advance_budget:
  ssq_budget (ssq_advance aliases view owner e saved ev tail) <= so_depth tail
Proof Cases_on `e` >> simp[ssq_advance_def] >> metis_tac[ssq_source_budget,so_capture_depth]
QED
Theorem ssq_drive_finishes:
  !fuel st trace out. ssq_budget st <= fuel /\
    ssq_drive fuel aliases view owner st = (trace,out) ==> ssq_budget out = 0
Proof
  Induct >> simp[ssq_drive_def] >> rpt gen_tac >> Cases_on `st` >>
  simp[ssq_budget_def,ssq_drive_def,UNCURRY,LET_THM] >> rw[] >> simp[ssq_budget_def] >>
  first_x_assum (qspec_then `ssq_advance aliases view owner s l l0 s0` mp_tac) >>
  simp[] >> metis_tac[ssq_advance_budget,LESS_EQ_TRANS,PAIR]
QED
Definition ssq_run_def:
  ssq_run aliases view owner cells p = ssq_drive (so_depth p) aliases view owner
    (ssq_observe aliases view owner (so_run cells [] [] p))
End
Definition ssq_score_def:
  ssq_score aliases view owner cells p =
    case SND (ssq_run aliases view owner cells p) of
      SSQGrade b k => SOME (b,k) | _ => NONE
End
Theorem ssq_full_run:
  ssq_run aliases view owner cells p = (trace,out) ==>
  ssq_inspect aliases view owner cells p trace = SOME out /\
  (out = SSQFault \/ ?b k. out = SSQGrade b k)
Proof
  simp[ssq_run_def,ssq_inspect_def] >> strip_tac >>
  conj_tac >- metis_tac[ssq_drive_replays] >>
  `ssq_budget out = 0` by metis_tac[ssq_source_budget,ssq_drive_finishes] >>
  Cases_on `out` >> gvs[ssq_budget_def]
QED

Theorem ssq_terminal_unique:
  !xs st ys x y.
    ssq_replay aliases view owner xs st = SOME x /\ ssq_budget x = 0 /\
    ssq_replay aliases view owner ys st = SOME y /\ ssq_budget y = 0 ==>
    xs = ys /\ x = y
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> Cases_on `st` >>
  simp[ssq_replay_def,ssq_budget_def] >> rw[] >> gvs[ssq_budget_def] >> metis_tac[]
QED
Theorem ssq_score_exact:
  ssq_score aliases view owner cells p = SOME (b,k) <=>
  ?trace. ssq_inspect aliases view owner cells p trace = SOME (SSQGrade b k)
Proof
  Cases_on `ssq_run aliases view owner cells p` >> imp_res_tac ssq_full_run >>
  simp[ssq_score_def] >> Cases_on `r` >> gvs[ssq_inspect_def]
  >- metis_tac[ssq_terminal_unique,ssq_budget_def,DB.fetch "-" "ssq_status_distinct"] >>
  eq_tac >- (rw[] >> metis_tac[]) >> strip_tac >>
  `SSQGrade b' k' = SSQGrade b k` by metis_tac[ssq_terminal_unique,ssq_budget_def] >> gvs[]
QED

(* The elaborator has flattened products to scalar cells, retaining the sort
   of each leaf. A numeric literal may represent Bool exactly at 0 and 1. *)
Definition ssq_leaf_types_def:
  ssq_leaf_types SONat = [SONat] /\ ssq_leaf_types SOBool = [SOBool] /\
  ssq_leaf_types (SOPair A B) = ssq_leaf_types A ++ ssq_leaf_types B
End

Definition ssq_scalar_def:
  ssq_scalar E (SOLit n) t = (t = SONat \/ (t = SOBool /\ n <= 1)) /\
  ssq_scalar E (SOCell i) t = (oEL i E = SOME t) /\
  ssq_scalar E (SOEvidence i f) t = F /\
  ssq_scalar E (SOAdd x y) t =
    (t = SONat /\ ssq_scalar E x SONat /\ ssq_scalar E y SONat) /\
  ssq_scalar E (SOEq x y) t = (t = SOBool /\
    ?u. (u = SOBool \/ u = SONat) /\ ssq_scalar E x u /\ ssq_scalar E y u) /\
  ssq_scalar E (SOIf c x y) t =
    (ssq_scalar E c SOBool /\ ssq_scalar E x t /\ ssq_scalar E y t)
End

Definition ssq_expr_def:
  ssq_expr E (SOExpr n ts) A =
     (n = 0 /\ LIST_REL (ssq_scalar E) ts (ssq_leaf_types A)) /\
  ssq_expr E (SOSelect n js ts) A =
     (n = 0 /\ js = [] /\ LIST_REL (ssq_scalar E) ts (ssq_leaf_types A))
End

Definition ssq_cells_def:
  ssq_cells E cells <=> LIST_REL so_value E cells
End

(* Signatures are in the source's lexical alias order. Appending the reply
   leaves gives the exact scope of the continuation's next scalar bindings. *)
Definition ssq_wf_def:
  ssq_wf sigs E (SOReturn A x) =
    (A = SOPair SOBool SONat /\ ssq_expr E x A) /\
  ssq_wf sigs E (SOBranch x yes no) =
    (ssq_expr E x SOBool /\ ssq_wf sigs E yes /\ ssq_wf sigs E no) /\
  ssq_wf sigs E (SOPerform i A B x k) =
    (oEL i sigs = SOME (A,B) /\ ssq_expr E x A /\
     ssq_wf sigs (E ++ ssq_leaf_types B) k)
End

Theorem ssq_bind_pure:
  ssq_expr E x A ==> so_bind_expression d base n x = x
Proof Cases_on `x` >> simp[ssq_expr_def,so_bind_expression_def]
QED

Theorem ssq_capture_pure:
  !p E d base n. ssq_wf sigs E p ==> so_capture d base n p = p
Proof Induct >> simp[ssq_wf_def,so_capture_def] >> metis_tac[ssq_bind_pure]
QED

Theorem ssq_cells_leaves:
  !B v. so_value B v ==> ssq_cells (ssq_leaf_types B) (so_leaves B v)
Proof
  Induct >> simp[ssq_leaf_types_def,so_leaves_def,so_value_def,ssq_cells_def] >>
  metis_tac[ssq_cells_def,LIST_REL_APPEND_suff]
QED

Theorem ssq_cells_extend:
  so_value B v /\ ssq_cells E cells ==>
    ssq_cells (E ++ ssq_leaf_types B) (cells ++ so_leaves B v)
Proof metis_tac[ssq_cells_leaves,ssq_cells_def,LIST_REL_APPEND_suff]
QED

(* The control observation always has the declared grade type or resolves to
   a declared lexical operation. A request retains the program's exact typed
   continuation, even after intermediate replies with nonempty journals. *)
Definition ssq_interface_def:
  ssq_interface sigs SOFault = T /\
  ssq_interface sigs (SOValue A v) =
    (A = SOPair SOBool SONat /\ so_value A v) /\
  ssq_interface sigs (SORequest i A B arg saved rows k) =
    (oEL i sigs = SOME (A,B) /\ so_value A arg /\
     ?E. ssq_cells E saved /\ ssq_wf sigs (E ++ ssq_leaf_types B) k)
End

Theorem ssq_wf_interface:
  !p E cells rows hist. ssq_wf sigs E p /\ ssq_cells E cells ==>
    ssq_interface sigs (so_run_with eval cells rows hist p)
Proof
  Induct >> rpt gen_tac >> simp[ssq_wf_def] >> strip_tac
  >- (Cases_on `hist` >> simp[so_run_with_def,ssq_interface_def] >>
      Cases_on `so_read eval cells rows s0` >> simp[ssq_interface_def] >>
      Cases_on `so_one (SOPair SOBool SONat) x` >> gvs[ssq_interface_def,so_one_exact])
  >- (simp[so_run_with_def] >> BasicProvers.every_case_tac >> gvs[ssq_interface_def] >> metis_tac[]) >>
  simp[so_run_with_def] >> Cases_on `so_read eval cells rows s0` >>
  simp[ssq_interface_def] >> Cases_on `so_one s2 x` >> simp[ssq_interface_def] >>
  Cases_on `hist` >> simp[ssq_interface_def] >- metis_tac[so_one_exact] >>
  PairCases_on `h` >> Cases_on `so_value s1 h0` >> simp[ssq_interface_def] >>
  metis_tac[ssq_cells_extend,ssq_capture_pure]
QED

Triviality ssq_read_cell:
  !cells i e. i < LENGTH cells ==>
    read_field (so_env cells e) i 7 = SOME (EL i cells)
Proof
  Induct >> simp[] >> gen_tac >> Cases >>
  gvs[so_env_def,read_field_def,safe_index_def,so_cell_def,ADD1]
QED

Triviality ssq_scalar_total:
  !s E cells t. ssq_scalar E s t /\ ssq_cells E cells ==>
   ?w. interpret (so_env cells rows) (so_lower (LENGTH cells) s) = SOME w /\ so_value t w
Proof
  Induct >> rpt gen_tac >> simp[ssq_scalar_def,so_lower_def,interpret_def]
  >- (rw[] >> simp[so_value_def])
  >- (simp[ssq_cells_def,LIST_REL_EL_EQN,oEL_EQ_EL] >> rw[] >>
      metis_tac[ssq_read_cell])
  >- (rpt strip_tac >> res_tac >> gvs[so_value_def])
  >- (rpt strip_tac >> res_tac >> gvs[so_value_def] >> rw[])
  >> strip_tac >> res_tac >> gvs[] >> rw[] >> gvs[]
QED

Triviality ssq_terms_total:
  !ts tys. LIST_REL (ssq_scalar E) ts tys /\ ssq_cells E cells ==>
     ?ws. so_terms cells rows ts = SOME ws /\ LIST_REL so_value tys ws
Proof
  Induct >> Cases_on `tys` >> simp[so_terms_def] >> rpt strip_tac >>
  res_tac >> gvs[] >> metis_tac[ssq_scalar_total]
QED

Triviality ssq_pack_leaves:
  !A ws. LIST_REL so_value (ssq_leaf_types A) ws ==>
     ?w. so_value A w /\ ws = so_leaves A w
Proof
  Induct >> simp[ssq_leaf_types_def,LIST_REL_CONS1,so_leaves_def,so_value_def]
  >- metis_tac[] >> simp[LIST_REL_SPLIT1] >> rpt strip_tac >> res_tac >>
  metis_tac[nfst_npair,nsnd_npair]
QED

Theorem ssq_expr_total:
  ssq_expr E x A /\ ssq_cells E cells ==>
    ?w. OPTION_BIND (so_read so_terms cells rows x) (so_one A) = SOME w /\ so_value A w
Proof
  Cases_on `x` >> simp[ssq_expr_def,so_read_def] >> rpt strip_tac >> gvs[so_gather_def] >>
  imp_res_tac ssq_terms_total >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >>
  imp_res_tac ssq_pack_leaves >> gvs[so_one_exact] >> metis_tac[]
QED

(* At an actual continuation boundary, well-typed pure control produces a
   value or an operation request. Any amount of following evidence is inert. *)
Theorem ssq_wf_progress:
  !p E cells rows. ssq_wf sigs E p /\ ssq_cells E cells ==>
    so_run cells rows [] p <> SOFault
Proof
  Induct >> rpt gen_tac >> simp[ssq_wf_def,so_run_def,so_run_with_def] >>
  strip_tac
  >- (`?v. OPTION_BIND (so_read so_terms cells rows s0) (so_one (SOPair SOBool SONat)) = SOME v` by metis_tac[ssq_expr_total] >> simp[])
  >- (`?v. OPTION_BIND (so_read so_terms cells rows s1) (so_one SOBool) = SOME v /\
           so_value SOBool v` by metis_tac[ssq_expr_total] >>
      gvs[OPTION_BIND_SOME,so_one_exact,so_value_def,so_leaves_def] >>
      Cases_on `v = 0` >> gvs[] >>
      metis_tac[so_run_def]) >>
  `?v. OPTION_BIND (so_read so_terms cells rows s0) (so_one s2) = SOME v` by metis_tac[ssq_expr_total] >> simp[]
QED

Theorem ssq_wf_resume_progress:
  ssq_wf sigs E p /\ ssq_cells E cells /\
  so_run cells rows h p = SORequest i A B arg saved evidence k /\ so_value B reply ==>
  so_run cells rows (h ++ [(reply,[])]) p <> SOFault
Proof
  rw[so_run_def] >>
  drule so_resume_request >> disch_then (qspecl_then [`reply`,`[]`,`[]`] mp_tac) >> simp[] >>
  disch_then (fn th => rewrite_tac[th]) >>
  `ssq_interface sigs (SORequest i A B arg saved evidence k)`
    by metis_tac[ssq_wf_interface] >>
  gvs[ssq_interface_def] >>
  metis_tac[ssq_wf_progress,ssq_capture_pure,ssq_cells_extend,so_run_def]
QED

Definition ssq_signatures_def:
  ssq_signatures aliases = MAP (λq. (ssq_dom q,ssq_cod q)) aliases
End

Triviality ssq_alias_slot:
  oEL i (ssq_signatures aliases) = SOME (A,B) ==>
    ?q. oEL i aliases = SOME q /\ A = ssq_dom q /\ B = ssq_cod q
Proof simp[ssq_signatures_def,oEL_EQ_EL,EL_MAP] >> strip_tac >> gvs[EL_MAP]
QED

Triviality ssq_iface_observe:
  result <> SOFault /\ ssq_interface (ssq_signatures aliases) result ==>
    ssq_observe aliases view owner result <> SSQFault
Proof
  Cases_on `result` >> simp[ssq_interface_def,ssq_observe_def,so_value_def] >>
  rpt strip_tac >> imp_res_tac ssq_alias_slot >> gvs[so_value_def]
QED

Triviality ssq_typed_observe:
  ssq_wf (ssq_signatures aliases) E p /\ ssq_cells E cells /\
  so_run cells rows h p <> SOFault ==>
  ssq_observe aliases view owner (so_run cells rows h p) <> SSQFault
Proof metis_tac[ssq_iface_observe,ssq_wf_interface,so_run_def]
QED

Triviality ssq_typed_request_advance:
  ssq_wf (ssq_signatures aliases) E p /\ ssq_cells E cells /\
  ssq_inspect aliases view owner cells p h = SOME (SSQAwait e saved ev tail) ==>
  ssq_advance aliases view owner e saved ev tail <> SSQFault
Proof
  strip_tac >>
  `ssq_observe aliases view owner (so_run cells [] (MAP ssq_reply h) p) =
    SSQAwait e saved ev tail` by metis_tac[ssq_inspected_source] >>
  drule ssq_resume_exact >> strip_tac >> asm_rewrite_tac[] >>
  irule ssq_typed_observe >> reverse conj_tac >- metis_tac[] >>
  gvs[ssq_request_exact,ssq_reply_def] >>
  metis_tac[ssq_wf_resume_progress,ssq_answer_typed]
QED

Theorem ssq_typed_replay_progress:
  ssq_wf (ssq_signatures aliases) E p /\ ssq_cells E cells ==>
  !h. ssq_inspect aliases view owner cells p h <> SOME SSQFault
Proof
  strip_tac >> ho_match_mp_tac SNOC_INDUCT >> conj_tac
  >- (simp[ssq_inspect_def,ssq_replay_def] >>
      metis_tac[ssq_typed_observe,ssq_wf_progress]) >>
  simp[SNOC_APPEND,ssq_inspect_extend] >> rpt strip_tac >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[ssq_typed_request_advance]
QED

Theorem ssq_score_total:
  ssq_wf (ssq_signatures aliases) E p /\ ssq_cells E cells ==>
  ssq_score aliases view owner cells p <> NONE
Proof
  strip_tac >> Cases_on `ssq_run aliases view owner cells p` >>
  drule ssq_full_run >> strip_tac >>
  gvs[ssq_score_def] >> metis_tac[ssq_typed_replay_progress]
QED

(* The first answer supplies the label used in the second request. The
   second presence bit distinguishes a zero-valued alternative from a miss. *)
Definition ssq_example_def:
  ssq_example =
    SOPerform 1 SONat (SOPair SOBool SONat) (SOExpr 0 [SOLit 0])
      (SOBranch (SOExpr 0 [SOCell 0])
        (SOPerform 0 (SOPair SONat SONat) (SOPair SOBool SONat)
          (SOExpr 0 [SOCell 1; SOLit 1])
          (SOReturn (SOPair SOBool SONat) (SOExpr 0 [SOCell 2; SOCell 3])))
        (SOReturn (SOPair SOBool SONat) (SOExpr 0 [SOLit 0; SOLit 0])))
End
Theorem ssq_example_trace:
  ssq_run [SSQAlternative;SSQCaseAt] (SSQView [(3,[7;0])] [] []) 5 [] ssq_example =
    ([SSQEntry 5 SSQCaseAt 0 (npair 1 3);
      SSQEntry 5 SSQAlternative (npair 3 1) (npair 1 0)], SSQGrade T 0) /\
  ssq_run [SSQAlternative;SSQCaseAt] (SSQView [(3,[7])] [] []) 5 [] ssq_example =
    ([SSQEntry 5 SSQCaseAt 0 (npair 1 3);
      SSQEntry 5 SSQAlternative (npair 3 1) (npair 0 0)], SSQGrade F 0)
Proof EVAL_TAC
QED
