Theory scopedFamilyLexical
Ancestors scopedReplyFamily residentSource residentExpr scopedOperationProgram option list pair pred_set

(* Agreement compares optional reads. In particular an unavailable field
   can stay unavailable across different row counts or differently sized rows. *)
Definition sfl_agree_def:
  sfl_agree env other fields <=>
    !i c. (i,c) IN fields ==> read_field env i c = read_field other i c
End

Definition sfl_present_def:
  sfl_present env fields <=>
    !i c. (i,c) IN fields ==> IS_SOME (read_field env i c)
End

Theorem sfl_union[simp]:
  (sfl_agree env other (a UNION b) <=> sfl_agree env other a /\ sfl_agree env other b) /\
  (sfl_present env (a UNION b) <=> sfl_present env a /\ sfl_present env b)
Proof simp[sfl_agree_def,sfl_present_def] >> metis_tac[]
QED

Theorem sfl_empty[simp]:
  sfl_agree env other {} /\ sfl_present env {}
Proof simp[sfl_agree_def,sfl_present_def]
QED

(* A failed operand stops the native expression evaluator. A successful
   SelectExpr checks both alternatives, whatever the condition's value. *)
Definition sfl_source_fields_def:
  sfl_source_fields env (Number n) = ({} : (num # num) set) /\
  sfl_source_fields env (Field i c) = {(i,c)} /\
  sfl_source_fields env (AddExpr a b) =
    sfl_source_fields env a UNION
      (if IS_SOME (interpret env a) then sfl_source_fields env b else {}) /\
  sfl_source_fields env (EqualExpr a b) =
    sfl_source_fields env a UNION
      (if IS_SOME (interpret env a) then sfl_source_fields env b else {}) /\
  sfl_source_fields env (SelectExpr t a b) =
    sfl_source_fields env t UNION
      (if IS_SOME (interpret env t) then
         sfl_source_fields env a UNION
           (if IS_SOME (interpret env a) then sfl_source_fields env b else {})
       else {})
End

local
  val replay = strip_tac >>
    rpt (first_x_assum (mp_tac o Q.SPECL [`env`,`other`])) >>
    simp[] >> rpt strip_tac >> gvs[] >>
    rpt (qpat_x_assum `SOME _ = interpret _ _` (assume_tac o SYM)) >>
    gvs[];
in
Theorem sfl_source_replay:
  !e env other. sfl_agree env other (sfl_source_fields env e) ==>
    interpret env e = interpret other e /\
    sfl_source_fields env e = sfl_source_fields other e
Proof
  Induct >> rpt gen_tac
  >- simp[interpret_def,sfl_source_fields_def]
  >- simp[interpret_def,sfl_source_fields_def,sfl_agree_def]
  >- (rename1 `sfl_source_fields env (AddExpr a b)` >>
      Cases_on `interpret env a` >> simp[interpret_def,sfl_source_fields_def] >>
      replay)
  >- (rename1 `sfl_source_fields env (EqualExpr a b)` >>
      Cases_on `interpret env a` >> simp[interpret_def,sfl_source_fields_def] >>
      replay)
  >> rename1 `sfl_source_fields env (SelectExpr t a b)` >>
     Cases_on `interpret env t` >> Cases_on `interpret env a` >>
     simp[interpret_def,sfl_source_fields_def] >> replay
QED

end

Theorem sfl_source_available:
  !e env. IS_SOME (interpret env e) <=> sfl_present env (sfl_source_fields env e)
Proof
  Induct >> rpt gen_tac
  >- simp[interpret_def,sfl_source_fields_def]
  >- simp[interpret_def,sfl_source_fields_def,sfl_present_def]
  >- (rename1 `sfl_source_fields env (AddExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,sfl_source_fields_def] >> metis_tac[])
  >- (rename1 `sfl_source_fields env (EqualExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,sfl_source_fields_def] >> metis_tac[])
  >> rename1 `sfl_source_fields env (SelectExpr t a b)` >>
     Cases_on `interpret env t` >> Cases_on `interpret env a` >> Cases_on `interpret env b` >>
     rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,sfl_source_fields_def] >> metis_tac[]
QED

Theorem sfl_source_full:
  !e env. IS_SOME (interpret env e) ==> sfl_source_fields env e = source_reads e
Proof
  Induct >> rpt gen_tac
  >- simp[source_reads_def,sfl_source_fields_def]
  >- simp[source_reads_def,sfl_source_fields_def]
  >- (rename1 `sfl_source_fields env (AddExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,source_reads_def,sfl_source_fields_def])
  >- (rename1 `sfl_source_fields env (EqualExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,source_reads_def,sfl_source_fields_def])
  >> rename1 `sfl_source_fields env (SelectExpr t a b)` >>
     Cases_on `interpret env t` >> Cases_on `interpret env a` >> Cases_on `interpret env b` >>
     rpt (first_x_assum (mp_tac o Q.SPEC `env`)) >> simp[interpret_def,source_reads_def,sfl_source_fields_def,UNION_ASSOC]
QED

(* Every failure stops at one unavailable field, independently of the size
   of the unvisited suffix. *)
Definition sfl_absent_fields_def:
  sfl_absent_fields env fields =
    {p | p IN fields /\ read_field env (FST p) (SND p) = NONE}
End

Theorem sfl_absent_union[simp]:
  sfl_absent_fields env (a UNION b) =
    sfl_absent_fields env a UNION sfl_absent_fields env b
Proof simp[EXTENSION,sfl_absent_fields_def] >> metis_tac[]
QED

Theorem sfl_absent_none:
  sfl_absent_fields env fields = {} <=> sfl_present env fields
Proof
  simp[EXTENSION,sfl_absent_fields_def,sfl_present_def,FORALL_PROD] >>
  metis_tac[option_CASES,IS_SOME_DEF]
QED

Triviality sfl_absent_success:
  interpret env e = SOME v ==> sfl_absent_fields env (sfl_source_fields env e) = {}
Proof strip_tac >> simp[sfl_absent_none,GSYM sfl_source_available]
QED

Theorem sfl_source_first_fault:
  !e env. interpret env e = NONE ==>
    ?p. sfl_absent_fields env (sfl_source_fields env e) = {p}
Proof
  Induct >> rpt gen_tac
  >- simp[interpret_def]
  >- (simp[interpret_def,sfl_source_fields_def] >> strip_tac >>
      qexists_tac `(n,n0)` >> simp[EXTENSION,sfl_absent_fields_def] >> metis_tac[FST,SND])
  >- (rename1 `interpret env (AddExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      imp_res_tac sfl_absent_success >>
      simp[interpret_def,sfl_source_fields_def] >> metis_tac[])
  >- (rename1 `interpret env (EqualExpr a b)` >>
      Cases_on `interpret env a` >> Cases_on `interpret env b` >>
      imp_res_tac sfl_absent_success >>
      simp[interpret_def,sfl_source_fields_def] >> metis_tac[])
  >> rename1 `interpret env (SelectExpr t a b)` >>
     Cases_on `interpret env t` >> Cases_on `interpret env a` >> Cases_on `interpret env b` >>
     imp_res_tac sfl_absent_success >>
     simp[interpret_def,sfl_source_fields_def] >> metis_tac[]
QED

Definition sfl_expr_fields_def:
  sfl_expr_fields env e = sfl_source_fields env (sf_lower e)
End

Triviality sfl_eval_agrees:
  sfl_agree env other (sfl_expr_fields env e) ==>
    sf_eval env e = sf_eval other e /\ sfl_expr_fields env e = sfl_expr_fields other e
Proof simp[sf_eval_def,sfl_expr_fields_def,sfl_source_replay]
QED

Triviality sfl_eval_present:
  IS_SOME (sf_eval env e) <=> sfl_present env (sfl_expr_fields env e)
Proof simp[sf_eval_def,sfl_expr_fields_def,sfl_source_available]
QED

(* A zero guard skips every ground expression. At an enabled case the
   receiver checks root, question and witness in order, so a failed root
   also makes the later two independent of this outcome. *)
Definition sfl_ground_fields_def:
  sfl_ground_fields env [] = {} /\
  sfl_ground_fields env (e::es) = sfl_expr_fields env e UNION
    (if IS_SOME (sf_eval env e) then sfl_ground_fields env es else {})
End

Definition sfl_case_fields_def:
  sfl_case_fields env (SFCase tag guard root question witness) =
    sfl_expr_fields env guard UNION
      (case sf_eval env guard of NONE => {} | SOME n =>
       if n = 0 then {} else sfl_ground_fields env [root;question;witness])
End

(* The first failed case suffices to reject a family. Later declarations
   need no lexical agreement in order to preserve that rejection. *)
Definition sfl_fields_def:
  sfl_fields env [] = {} /\
  sfl_fields env (c::cs) =
    sfl_case_fields env c UNION
    (if IS_SOME (sf_one (sf_eval env) c) then sfl_fields env cs else {})
End

Triviality sfl_case_replay:
  sfl_agree env other (sfl_case_fields env c) ==>
    sf_one (sf_eval env) c = sf_one (sf_eval other) c /\
    sfl_case_fields env c = sfl_case_fields other c
Proof
  Cases_on `c` >> rename1 `SFCase tag g r q w` >>
  Cases_on `sf_eval env g` >> simp[sfl_case_fields_def,sfl_ground_fields_def]
  >- (strip_tac >> imp_res_tac sfl_eval_agrees >> gvs[sf_one_def]) >>
  Cases_on `x = 0` >> simp[]
  >- (strip_tac >> imp_res_tac sfl_eval_agrees >> gvs[sf_one_def]) >>
  Cases_on `sf_eval env r` >> Cases_on `sf_eval env q` >> simp[] >>
  strip_tac >> imp_res_tac sfl_eval_agrees >> gvs[sf_one_def]
QED

Triviality sfl_case_present:
  IS_SOME (sf_one (sf_eval env) c) <=> sfl_present env (sfl_case_fields env c)
Proof
  Cases_on `c` >> rename1 `SFCase tag g r q w` >>
  Cases_on `sf_eval env g` >> simp[sf_one_def,sfl_case_fields_def,GSYM sfl_eval_present] >>
  Cases_on `x = 0` >> simp[sfl_ground_fields_def,GSYM sfl_eval_present] >>
  Cases_on `sf_eval env r` >> Cases_on `sf_eval env q` >> Cases_on `sf_eval env w` >> simp[GSYM sfl_eval_present]
QED

Theorem sfl_require_replay:
  !cs env other. sfl_agree env other (sfl_fields env cs) ==>
    sf_require env cs = sf_require other cs /\ sfl_fields env cs = sfl_fields other cs
Proof
  Induct >- simp[sf_require_def,sf_require_with_def,sfl_fields_def] >>
  rpt gen_tac >> Cases_on `sf_one (sf_eval env) h` >>
  simp[sfl_fields_def] >> strip_tac >> imp_res_tac sfl_case_replay >>
  gvs[sf_require_def,sf_require_with_def] >> metis_tac[]
QED

Theorem sfl_require_available:
  !cs env. IS_SOME (sf_require env cs) <=> sfl_present env (sfl_fields env cs)
Proof
  Induct >- simp[sf_require_def,sf_require_with_def,sfl_fields_def] >>
  rpt gen_tac >> first_x_assum (qspec_then `env` mp_tac) >>
  Cases_on `sf_one (sf_eval env) h` >>
  simp[sfl_fields_def,GSYM sfl_case_present,sf_require_def,sf_require_with_def] >>
  Cases_on `sf_require_with (sf_eval env) cs` >> fs[sf_require_def]
QED

Triviality sfl_eval_fault:
  (sf_eval env e = NONE ==> ?p. sfl_absent_fields env (sfl_expr_fields env e) = {p}) /\
  (!v. sf_eval env e = SOME v ==> sfl_absent_fields env (sfl_expr_fields env e) = {})
Proof
  rw[sf_eval_def,sfl_expr_fields_def] >> metis_tac[sfl_source_first_fault,sfl_absent_success]
QED

Theorem sfl_one_first_fault:
  sf_one (sf_eval env) c = NONE ==> ?p. sfl_absent_fields env (sfl_case_fields env c) = {p}
Proof
  Cases_on `c` >> rename1 `SFCase tag g r q w` >>
  Cases_on `sf_eval env g` >> simp[sf_one_def,sfl_case_fields_def]
  >- metis_tac[sfl_eval_fault] >>
  Cases_on `x = 0` >> simp[] >>
  Cases_on `sf_eval env r` >> Cases_on `sf_eval env q` >> Cases_on `sf_eval env w` >>
  imp_res_tac (CONJUNCT2 sfl_eval_fault) >>
  simp[sfl_ground_fields_def] >> metis_tac[sfl_eval_fault]
QED

Theorem sfl_require_first_fault:
  !cs env. sf_require env cs = NONE ==> ?p. sfl_absent_fields env (sfl_fields env cs) = {p}
Proof
  Induct >- simp[sf_require_def,sf_require_with_def] >> rpt gen_tac >>
  Cases_on `sf_one (sf_eval env) h` >> simp[sfl_fields_def,sf_require_def,sf_require_with_def]
  >- metis_tac[sfl_one_first_fault] >>
  `sfl_absent_fields env (sfl_case_fields env h) = {}`
      by simp[sfl_absent_none,GSYM sfl_case_present] >>
  simp[] >> metis_tac[sf_require_def]
QED

(* Once envelope checks admit the call, unavailable identifies a single
   blocking lexical coordinate. Satisfying it may expose a later read. *)
Theorem sfl_gate_unavailable:
  sf_wf (SFEdition A v cs) /\ LENGTH q = 7 /\ row = q ++ [LAST row] /\
  so_value A (LAST row) /\ EVERY (\r. LENGTH r = 8) journal ==>
  (sf_gate fs (SFEdition A v cs) q row journal = SFUnavailable <=>
     ?p. sfl_absent_fields (row::journal) (sfl_fields (row::journal) cs) = {p})
Proof
  strip_tac >>
  `~(~sf_wf (SFEdition A v cs) \/ LENGTH q <> 7 \/ row <> q ++ [LAST row] \/
       ~so_value A (LAST row) \/ ~EVERY (\r. LENGTH r = 8) journal)` by metis_tac[] >>
  pop_assum (fn th => pure_rewrite_tac[sf_gate_def,EQF_INTRO th,COND_CLAUSES]) >>
  Cases_on `sf_require (row::journal) cs`
  >- (pure_rewrite_tac[option_CLAUSES] >> metis_tac[sfl_require_first_fault]) >>
  `sfl_absent_fields (row::journal) (sfl_fields (row::journal) cs) = {}`
      by metis_tac[sfl_absent_none,sfl_require_available,IS_SOME_DEF] >>
  pop_assum (fn th => pure_rewrite_tac[th]) >>
  Cases_on `sf_holes fs x = []` >> simp[]
QED

Triviality sfl_filter_facts:
  !xs. (!t. MEM t xs ==> (MEM t fs <=> MEM t gs)) ==>
    FILTER (\t. ~MEM t fs) xs = FILTER (\t. ~MEM t gs) xs
Proof Induct >> simp[] >> metis_tac[]
QED

Triviality sfl_holes_cong:
  (!t. MEM t (MAP SND slots) ==> (MEM t fs <=> MEM t gs)) ==>
    sf_holes fs slots = sf_holes gs slots
Proof
  strip_tac >> rw[sf_holes_def] >> metis_tac[sfl_filter_facts]
QED

(* Structural journal admission and the evidence actually requested by
   this invocation suffice for replay of the entire gate verdict. *)
Theorem sfl_live_gate:
  sfl_agree (row::j) (row::h) (sfl_fields (row::j) cs) /\
  (EVERY (\s. LENGTH s = 8) j <=> EVERY (\s. LENGTH s = 8) h) /\
  (!slots t. sf_require (row::j) cs = SOME slots /\ MEM t (MAP SND slots) ==>
      (MEM t fs <=> MEM t gs)) ==>
  sf_gate fs (SFEdition A v cs) q row j = sf_gate gs (SFEdition A v cs) q row h
Proof
  strip_tac >>
  `sf_require (row::j) cs = sf_require (row::h) cs`
    by metis_tac[sfl_require_replay] >>
  Cases_on `sf_require (row::j) cs`
  >- (fs[sf_gate_def] >> metis_tac[]) >>
  `sf_holes fs x = sf_holes gs x` by (irule sfl_holes_cong >> metis_tac[]) >>
  qpat_x_assum `SOME x = _` (assume_tac o SYM) >>
  asm_rewrite_tac[sf_gate_def] >> simp[]
QED

(* Extending the partial table of lexical cells preserves the obligations
   and the actual footprint of an invocation that already formed. *)
Theorem sfl_preserving_fields:
  (!i c n. read_field env i c = SOME n ==> read_field other i c = SOME n) /\
  sf_require env cs = SOME slots ==>
    sf_require other cs = SOME slots /\ sfl_fields other cs = sfl_fields env cs
Proof
  strip_tac >>
  `IS_SOME (sf_require env cs)` by simp[] >>
  `sfl_present env (sfl_fields env cs)` by metis_tac[sfl_require_available] >>
  `sfl_agree env other (sfl_fields env cs)` by
    (fs[sfl_agree_def,sfl_present_def,IS_SOME_EXISTS] >> metis_tac[]) >>
  metis_tac[sfl_require_replay]
QED

Theorem sfl_gate_append_journal:
  sf_gate fs edition q row prior <> SFUnavailable /\ EVERY (\r. LENGTH r = 8) more ==>
  sf_gate fs edition q row (prior ++ more) = sf_gate fs edition q row prior
Proof
  Cases_on `edition` >> rename1 `SFEdition A v cs` >>
  Cases_on `sf_require (row::prior) cs` >>
  simp[sf_gate_def] >> strip_tac >>
  `sf_require ((row::prior) ++ more) cs = SOME x` by
    metis_tac[sfl_preserving_fields,read_field_append_some] >>
  gvs[EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF] >> metis_tac[]
QED

Triviality sfl_last_slot:
  !q. safe_index (q ++ [answer]) (LENGTH q) = SOME answer
Proof Induct >> simp[safe_index_def]
QED

(* An executable family whose result selects the previous invocation's
   journal answer. Enabling the case first creates a lexical demand, then
   creates an evidence demand for the particular answer that arrived. *)
Theorem sfl_guard_wakes_obligation:
  LENGTH q = 7 /\ LENGTH issued = 7 ==>
  let ed = SFEdition SONat rev [SFCase name (SFEq SFResult (SFLit expected))
                               (SFLit root) (SFLit key) (SFJournal 0 7)] ;
      run = \answer journal. sf_gate fs ed q (q ++ [answer]) journal in
    run (SUC expected) [] = SFPaid [] /\
    run expected [] = SFUnavailable /\
    !value. run expected [issued ++ [value]] =
      if MEM (root,key,value) fs then SFPaid [(name,root,key,value)]
      else SFWait [(name,root,key,value)] [(root,key,value)]
Proof
  strip_tac >>
  `!v. safe_index (q ++ [v]) 7 = SOME v /\ safe_index (issued ++ [v]) 7 = SOME v`
     by metis_tac[sfl_last_slot] >>
  simp[LET_THM,sf_gate_def,sf_wf_def,sf_case_wf_def,sf_type_def,so_value_def,
       sf_require_def,sf_require_with_def,sf_one_def,sf_eval_def,sf_lower_def,
       interpret_def,read_field_def,safe_index_def,sf_holes_def] >>
  gen_tac >> Cases_on `MEM (root,key,value) fs` >> simp[nub_def]
QED
