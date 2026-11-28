Theory scopedOperationExecution
Ancestors scopedOperationDispatch scopedOperationProgram residentExecution residentSubscription requestMoveExecution vatWire vatTranslation
          interactionNetExecution interactionNet
          residentSource residentExpr ml_translator rich_list list option arithmetic

(* Products send one opcode-8 request per author-supplied scalar body.
   Each request reads the same lexical bank. A failed body has its own
   native refusal, including when earlier bodies already returned values. *)
Definition soe_call_def:
  soe_call env e out <=>
    AppReturns (LIST_TYPE NUM (8::LENGTH env::(FLAT env ++ compile_source e)))
      vat_wire_v (LIST_TYPE NUM out)
End

Definition soe_product_def:
  soe_product env es vs <=> LIST_REL (rs_operand env) es vs
End

Definition soe_stopped_def:
  soe_stopped env es prefix <=>
    ?pre bad tail. es = pre ++ bad::tail /\ soe_product env pre prefix /\ soe_call env bad [0]
End

Theorem soe_call_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  (soe_call env e out <=> out = case interpret env e of NONE => [0] | SOME n => [1;n])
Proof
  strip_tac >> simp[soe_call_def,worker_returns_exact,resident_wire_source,EQ_SYM_EQ]
QED

Triviality soe_mmap:
  !es vs. LIST_REL (\e n. interpret env e = SOME n) es vs <=>
          OPT_MMAP (interpret env) es = SOME vs
Proof
  Induct >> Cases_on `vs` >> simp[] >> gen_tac >>
  Cases_on `interpret env h` >> simp[] >> Cases_on `OPT_MMAP (interpret env) es` >> simp[]
QED

Theorem soe_product_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  (soe_product env es vs <=> OPT_MMAP (interpret env) es = SOME vs)
Proof
  strip_tac >>
  `rs_operand env = (\e n. interpret env e = SOME n)` by simp[FUN_EQ_THM,rs_operand_exact] >>
  simp[soe_product_def,soe_mmap]
QED

Theorem soe_first_refusal:
  EVERY (\r. LENGTH r = 8) env ==>
  (soe_stopped env es prefix <=>
   ?pre bad tail. es = pre ++ bad::tail /\ OPT_MMAP (interpret env) pre = SOME prefix /\
     interpret env bad = NONE)
Proof
  strip_tac >>
  `!bad. soe_call env bad [0] <=> interpret env bad = NONE` by
    (gen_tac >> Cases_on `interpret env bad` >> simp[soe_call_exact]) >>
  simp[soe_stopped_def,soe_product_exact]
QED

Theorem soe_product_available:
  EVERY (\r. LENGTH r = 8) env ==>
  ((?vs. soe_product env es vs) <=>
    !e i f. MEM e es /\ (i,f) IN source_reads e ==> IS_SOME (read_field env i f))
Proof
  strip_tac >> simp[soe_product_exact,GSYM IS_SOME_EXISTS,IS_SOME_OPT_MMAP,
    EVERY_MAP,EVERY_MEM,source_reads_available_iff] >> metis_tac[]
QED

(* A checked answer is the row appended by the caller. The seven-word
   question fixes all of its address fields before any body may read it. *)
Definition soe_fill_def:
  soe_fill env q row es vs <=> rs_admit q row /\ soe_product (env ++ [row]) es vs
End

Theorem soe_fill_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  (soe_fill env q row es vs <=> LENGTH q = 7 /\ ?answer.
     row = q ++ [answer] /\ OPT_MMAP (interpret (env ++ [row])) es = SOME vs)
Proof
  strip_tac >> Cases_on `rs_admit q row`
  >- (`LENGTH q = 7 /\ ?v. row = q ++ [v]` by metis_tac[rs_admit_exact] >>
      `EVERY (\r. LENGTH r = 8) (env ++ [row])` by simp[] >>
      simp[soe_fill_def,soe_product_exact] >> metis_tac[]) >>
  simp[soe_fill_def] >> metis_tac[rs_admit_exact]
QED

(* This component driver uses the exact return from each worker call and
   stops at the first refusal, without evaluating the later components. *)
Definition soe_vector_def:
  soe_vector env [] = SOME [] /\
  soe_vector env (e::es) =
    case vat_wire (8::LENGTH env::(FLAT env ++ compile_source e)) of
      [1;n] => OPTION_MAP (CONS n) (soe_vector env es) | _ => NONE
End

Theorem soe_vector_exact:
  EVERY (\r. LENGTH r = 8) env ==>
  !es. soe_vector env es = OPT_MMAP (interpret env) es
Proof
  strip_tac >> Induct >> simp[soe_vector_def,resident_wire_source] >>
  Cases_on `interpret env h` >> simp[] >> Cases_on `OPT_MMAP (interpret env) es` >> simp[]
QED

Theorem soe_vector_returns:
  EVERY (\r. LENGTH r = 8) env ==>
  (soe_vector env es = SOME vs <=> LIST_REL (rs_operand env) es vs)
Proof simp[GSYM soe_product_def,soe_product_exact,soe_vector_exact]
QED

Definition soe_terms_def:
  soe_terms cells rows ts =
    soe_vector (so_env cells rows) (MAP (so_lower (LENGTH cells)) ts)
End

Theorem soe_bank_width:
  EVERY (\r. LENGTH r = 8) (so_env cells rows) <=> EVERY (\r. LENGTH r = 8) rows
Proof simp[so_env_def,EVERY_MAP,so_cell_def]
QED

Triviality soe_term_components:
  !ts. OPT_MMAP (interpret (so_env cells rows)) (MAP (so_lower (LENGTH cells)) ts) =
       so_terms cells rows ts
Proof
  Induct >> simp[so_terms_def] >>
  Cases_on `interpret (so_env cells rows) (so_lower (LENGTH cells) h)` >> simp[] >>
  Cases_on `so_terms cells rows ts` >> simp[]
QED

Theorem soe_terms_exact:
  EVERY (\r. LENGTH r = 8) rows ==> soe_terms cells rows ts = so_terms cells rows ts
Proof simp[soe_terms_def,soe_vector_exact,soe_bank_width,soe_term_components]
QED

Triviality soe_gather_every:
  !ss rs. EVERY P rows /\ so_gather rows ss = SOME rs ==> EVERY P rs
Proof
  Induct >> simp[so_gather_def] >> Cases >>
  simp[so_gather_def,OPTION_BIND_SOME,OPTION_MAP_EQ_SOME] >>
  rpt strip_tac >> gvs[] >> metis_tac[EVERY_EL,oEL_EQ_EL]
QED

Theorem soe_read_exact:
  EVERY (\r. LENGTH r = 8) rows ==>
  so_read soe_terms cells rows expression = so_read so_terms cells rows expression
Proof
  strip_tac >> Cases_on `expression`
  >- simp[so_read_def,soe_terms_exact,EVERY_TAKE] >>
  rename1 `SOSelect need ss ts` >>
  Cases_on `so_gather rows ss` >> simp[so_read_def] >>
  rename1 `so_gather rows ss = SOME selection` >>
  `EVERY (\r. LENGTH r = 8) selection` by metis_tac[soe_gather_every] >>
  simp[soe_terms_exact,EVERY_TAKE]
QED

(* A product argument names one typed wire word. The scalar returns are
   exactly its leaves, in order. A guard retained from a discarded
   projection must still be covered before the component calls occur. *)
Theorem soe_typed_argument:
  EVERY (\r. LENGTH r = 8) rows ==>
  (OPTION_BIND (so_read soe_terms cells rows (SOExpr need ts)) (so_one A) = SOME arg <=>
    need <= LENGTH rows /\ so_value A arg /\
    LIST_REL (rs_operand (so_env cells (TAKE need rows)))
      (MAP (so_lower (LENGTH cells)) ts) (so_leaves A arg))
Proof
  strip_tac >> Cases_on `need <= LENGTH rows` >>
  simp[so_read_def,soe_terms_def,OPTION_BIND_SOME,so_one_exact,soe_vector_returns,soe_bank_width,EVERY_TAKE] >>
  metis_tac[]
QED

Theorem soe_selected_argument:
  EVERY (\r. LENGTH r = 8) rows ==>
  (OPTION_BIND (so_read soe_terms cells rows (SOSelect need ss ts)) (so_one A) = SOME arg <=>
    need <= LENGTH rows /\ so_value A arg /\ ?selected.
    so_gather rows ss = SOME selected /\
    LIST_REL (rs_operand (so_env cells (TAKE need rows ++ selected)))
      (MAP (so_lower (LENGTH cells)) ts) (so_leaves A arg))
Proof
  strip_tac >> Cases_on `need <= LENGTH rows` >> Cases_on `so_gather rows ss` >>
  simp[so_read_def] >>
  rename1 `so_gather rows ss = SOME selected` >>
  `EVERY (\r. LENGTH r = 8) (TAKE need rows ++ selected)`
    by metis_tac[EVERY_APPEND,EVERY_TAKE,soe_gather_every] >>
  simp[soe_terms_def,OPTION_BIND_SOME,so_one_exact,soe_vector_returns,soe_bank_width] >> metis_tac[]
QED

(* Distinguish a missing lexical receipt from a missing field in an actual
   scalar body. A projected-away selector can still cause the former. *)
Theorem soe_selected_available:
  EVERY (\r. LENGTH r = 8) rows ==>
  (IS_SOME (so_read soe_terms cells rows (SOSelect need ss ts)) <=>
   need <= LENGTH rows /\ ?selected.
     so_gather rows ss = SOME selected /\
     !e i field. MEM e (MAP (so_lower (LENGTH cells)) ts) /\ (i,field) IN source_reads e ==>
       IS_SOME (read_field (so_env cells (TAKE need rows ++ selected)) i field))
Proof
  strip_tac >> Cases_on `need <= LENGTH rows` >> Cases_on `so_gather rows ss` >>
  simp[so_read_def] >>
  rename1 `so_gather rows ss = SOME selected` >>
  `EVERY (\r. LENGTH r = 8) (so_env cells (TAKE need rows ++ selected))`
    by metis_tac[soe_bank_width,EVERY_APPEND,EVERY_TAKE,soe_gather_every] >>
  simp[soe_terms_def,IS_SOME_EXISTS,soe_vector_returns,GSYM soe_product_def,soe_product_available]
QED

Theorem soe_named_request:
  EVERY (\r. LENGTH r = 8) rows ==>
  (so_run_with soe_terms cells rows [] (SOPerform alias A B (SOExpr need ts) continuation) =
    SORequest alias A B arg cells rows continuation <=>
    need <= LENGTH rows /\ so_value A arg /\
    LIST_REL (rs_operand (so_env cells (TAKE need rows)))
      (MAP (so_lower (LENGTH cells)) ts) (so_leaves A arg))
Proof simp[so_run_with_def,AllCaseEqs(),soe_typed_argument]
QED

(* Reply leaves extend the lexical cells. Only their separately admitted
   evidence rows extend the evidence bank. This comparison includes every
   named call, branch, guarded projected operand and source fault. *)
Theorem soe_program_exact:
  !p cells rows replies. EVERY (\r. LENGTH r = 8) rows /\
    EVERY (\r. EVERY (\a. LENGTH a = 8) (SND r)) replies ==>
    so_run_with soe_terms cells rows replies p = so_run cells rows replies p
Proof
  rewrite_tac[so_run_def] >> completeInduct_on `so_depth p` >>
  gen_tac >> disch_then SUBST_ALL_TAC >> Cases_on `p` >>
  rpt gen_tac >> strip_tac >> simp[so_run_with_def,soe_read_exact] >>
  BasicProvers.every_case_tac >> gvs[so_depth_def] >>
  metis_tac[EVERY_APPEND,so_capture_depth,DECIDE ``a < SUC (a+b) /\ b < SUC (a+b) /\ a < SUC a``]
QED

(* The returned word enters a typed lexical binder only after opcode 7
   admits the complete addressed question. The saved continuation retains
   the argument cells and evidence of its actual issuing run. *)
Theorem soe_admitted_resume:
  so_run_with soe_terms cells rows history p = SORequest alias A B arg saved evidence continuation /\
  LENGTH q = 7 ==>
  ((rs_admit q row /\
    so_run_with soe_terms cells rows (history ++ (LAST row,[row])::rest) p = out) <=>
   ?answer. row = q ++ [answer] /\
     (if so_value B answer then
        so_run_with soe_terms (saved ++ so_leaves B answer) (evidence ++ [row]) rest
          (so_capture 0 (LENGTH evidence) 1 continuation)
      else SOFault) = out)
Proof
  strip_tac >> drule so_resume_request >> strip_tac >> simp[rs_admit_exact] >>
  eq_tac >> rpt strip_tac >> gvs[] >> metis_tac[LAST_SNOC,SNOC_APPEND]
QED

Definition soe_route_fields_def:
  soe_route_fields (IRoute provider sink slot epoch origin) = [provider;sink;slot;epoch;origin]
End

Definition soe_route_packet_def:
  soe_route_packet bound incoming permit prior cursor =
    [1n; if IS_SOME bound then 1 else 0] ++
    (case bound of NONE => [0;0;0;0;0] | SOME r => soe_route_fields r) ++
    soe_route_fields incoming ++
    [if permit then 1 else 0; case prior of NONE => 0 | SOME i => SUC i; cursor; 1]
End

Definition soe_deliver_def:
  soe_deliver bound incoming permit prior cursor <=>
    AppReturns (LIST_TYPE NUM (soe_route_packet bound incoming permit prior cursor))
      inet_wire_v (LIST_TYPE NUM [2])
End

Triviality soe_word_overlap:
  AppReturns P cl Q /\ AppReturns P cl R /\ P v ==> ?u. Q u /\ R u
Proof
  rw[AppReturns_def] >> rpt (first_x_assum (qspec_then `v` assume_tac)) >>
  gvs[] >> first_x_assum (qspec_then `[]` strip_assume_tac) >>
  first_x_assum (qspec_then `[]` strip_assume_tac) >> gvs[] >> metis_tac[eval_rel_11]
QED

Triviality soe_words_injective:
  !xs ys v. LIST_TYPE NUM xs v /\ LIST_TYPE NUM ys v ==> xs = ys
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[LIST_TYPE_def,NUM_def,INT_def] >>
  rw[] >> gvs[] >> metis_tac[]
QED

val soe_rep = MATCH_MP IsTypeRep_LIST (CONJUNCT1 IsTypeRep_NUM_BOOL)
  |> REWRITE_RULE [IsTypeRep_def];

Theorem soe_word_worker_exact:
  AppReturns (LIST_TYPE NUM ws) cl (LIST_TYPE NUM expected) ==>
  (AppReturns (LIST_TYPE NUM ws) cl (LIST_TYPE NUM out) <=> expected = out)
Proof
  strip_tac >> reverse eq_tac >- (strip_tac >> gvs[]) >> strip_tac >>
  `?u. LIST_TYPE NUM out u /\ LIST_TYPE NUM expected u`
    by metis_tac[soe_word_overlap,soe_rep] >>
  metis_tac[soe_words_injective]
QED

Theorem soe_routing_returns:
  AppReturns (LIST_TYPE NUM ws) inet_wire_v (LIST_TYPE NUM out) <=> inet_wire ws = out
Proof irule soe_word_worker_exact >> simp[inet_wire_returns]
QED

Theorem soe_deliver_exact:
  soe_deliver bound incoming permit prior cursor <=> iplan bound incoming permit prior cursor T = 2
Proof
  Cases_on `incoming` >> Cases_on `bound`
  >- (Cases_on `prior` >> Cases_on `permit` >>
      simp[soe_deliver_def,soe_routing_returns,soe_route_packet_def,soe_route_fields_def,
           inet_wire_def,iplan_def]) >>
  rename1 `SOME r` >> Cases_on `r` >> Cases_on `prior` >> Cases_on `permit` >>
  simp[soe_deliver_def,soe_routing_returns,soe_route_packet_def,soe_route_fields_def,inet_wire_def]
QED

(* Request and return occupy distinct directional bindings. An authorized
   request cannot discharge a stale return cursor or a mismatched reply. *)
Theorem soe_roundtrip_gate:
  (soe_deliver outbound request gp prior n /\ soe_deliver inbound reply gr previous m /\ rs_admit q row) <=>
    iplan outbound request gp prior n T = 2 /\ iplan inbound reply gr previous m T = 2 /\
    LENGTH q = 7 /\ ?v. row = q ++ [v]
Proof simp[soe_deliver_exact,rs_admit_exact]
QED

(* The same occurrence tree and completion-order journal witness both runs.
   Each request and reply is checked on its own link and at its own cursor.
   Handlers can themselves suspend, call another installed handler and resume. *)
Theorem soe_dispatch_exact:
  sod_rows rows ==>
  (sod_exec soe_terms soe_deliver rs_admit cuts stack caller links cells rows p A v receipts journal <=>
   sod_exec so_terms sod_event admit_row cuts stack caller links cells rows p A v receipts journal)
Proof
  strip_tac >> irule sod_exec_transport >>
  simp[FUN_EQ_THM,soe_deliver_exact,sod_event_def,rs_admit_exact,admission_exact] >>
  rw[sod_rows_def,GSYM so_run_def] >> simp[soe_program_exact]
QED

(* Read off the exact three native admission calls for a completed demand.
   The return packet carries its own descendants' completed rows. *)
Theorem soe_occurrence_packets:
  sod_open soe_deliver opening stack caller links alias A B arg binding handler history q
    (SODTransit a b r n sent) /\
  sod_home soe_deliver rs_admit arrival publication stack caller binding answer q children row
    (SODTransit c d s m received) ==>
  a = caller /\ b = sod_site binding /\ c = b /\ d = a /\
  sent = q ++ LENGTH history::FLAT history /\
  row = q ++ [answer] /\ received = row ++ LENGTH children::FLAT children /\
  AppReturns (LIST_TYPE NUM (soe_route_packet (opening.channels F a b) r
    (opening.permitted r) (opening.prior r) n)) inet_wire_v (LIST_TYPE NUM [2]) /\
  AppReturns (LIST_TYPE NUM (soe_route_packet (arrival.channels T c d) s
    (arrival.permitted s) (arrival.prior s) m)) inet_wire_v (LIST_TYPE NUM [2]) /\
  AppReturns (LIST_TYPE NUM (7::(q ++ row))) vat_wire_v (LIST_TYPE NUM [1])
Proof
  simp[sod_open_def,sod_home_def,sod_routed_def,sod_packet_def,soe_deliver_def,rs_admit_def] >>
  rpt strip_tac >> gvs[]
QED
