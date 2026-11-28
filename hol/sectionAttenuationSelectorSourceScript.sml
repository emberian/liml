Theory sectionAttenuationSelectorSource
Ancestors sectionAttenuationSelector sectionDisclosure sectionDisclosureInterface
          scopedOperationProgram list option pair arithmetic numpair

(* Lexical slots use the program's declaration order. Method codes are the
   public section-view interface. The two components of Step are a local
   label and a local step index; neither addresses a private source. *)
Definition sax_query_def:
  sax_query method n =
    if method = 0 then SOME (SDSlot n) else if method = 1 then SOME (SDMember n) else
    if method = 2 then SOME (SDReading n) else if method = 3 then SOME (SDOrigin n) else
    if method = 4 then SOME (SDStep (nfst n) (nsnd n)) else NONE
End

Definition sax_arg_def:
  sax_arg (SDSlot a) = a /\ sax_arg (SDMember a) = a /\ sax_arg (SDReading a) = a /\
  sax_arg (SDOrigin a) = a /\ sax_arg (SDStep a j) = npair a j
End

Definition sax_dom_def:
  sax_dom (SDStep a j) = SOPair SONat SONat /\ sax_dom _ = SONat
End

Definition sax_cod_def:
  sax_cod (SDReading a) = SONat /\ sax_cod (SDMember a) = SOBool /\
  sax_cod _ = SOPair SOBool SONat
End

Theorem sax_query_exact:
  sax_query method n = SOME q <=> method = sdi_method q /\ n = sax_arg q
Proof
  Cases_on `q` >> simp[sax_query_def,sdi_method_def,sax_arg_def] >>
  rw[] >> gvs[] >> metis_tac[npair,nfst_npair,nsnd_npair]
QED

Definition sax_word_def:
  sax_word (SDNat x) = x /\ sax_word (SDBool b) = (if b then 1 else 0) /\
  sax_word (SDLocal b x) = npair (if b then 1 else 0) x
End

Definition sax_reply_def:
  sax_reply (q,answer) = (sax_word answer,[]:num list list)
End

(* Absent local addresses have the unique representation (false,0).
   A present local zero is (true,0), including at slot zero. *)
Definition sax_shape_def:
  (sax_shape q (SDNat n) <=> sax_cod q = SONat) /\
  (sax_shape q (SDBool b) <=> sax_cod q = SOBool) /\
  (sax_shape q (SDLocal b n) <=> sax_cod q = SOPair SOBool SONat /\ (b \/ n = 0))
End

Theorem sax_local_read:
  !opt. sax_shape (SDSlot i) (sd_local opt) /\
    so_value (SOPair SOBool SONat) (sax_word (sd_local opt))
Proof Cases >> simp[sax_shape_def,sax_cod_def,sd_local_def,sax_word_def,so_value_def]
QED

Theorem sax_read_shaped:
  !q. sax_shape q (sd_read rows q)
Proof
  `!q opt. sax_cod q = SOPair SOBool SONat ==> sax_shape q (sd_local opt)`
     by (gen_tac >> Cases >> simp[sd_local_def,sax_shape_def]) >>
  Cases >> simp[sd_read_def,sax_cod_def,sax_shape_def]

QED

Theorem sax_shape_word:
  sax_shape q answer ==> so_value (sax_cod q) (sax_word answer)
Proof Cases_on `answer` >> simp[sax_shape_def,sax_word_def,so_value_def] >> rw[] >> simp[so_value_def]
QED

Definition sax_dispatch_def:
  sax_dispatch aliases SOFault = SASRefuse /\
  sax_dispatch aliases (SOValue A n) = (if A = SONat then SASPick n else SASRefuse) /\
  sax_dispatch aliases (SORequest slot A B arg saved ev tail) =
    (case OPTION_BIND (oEL slot aliases) (λmethod. sax_query method arg) of
       NONE => SASRefuse | SOME q =>
         if A = sax_dom q /\ B = sax_cod q then SASAsk q else SASRefuse)
End

Theorem sax_dispatch_ask:
  sax_dispatch aliases res = SASAsk q <=>
  ?slot saved ev tail. oEL slot aliases = SOME (sdi_method q) /\
    res = SORequest slot (sax_dom q) (sax_cod q) (sax_arg q) saved ev tail
Proof Cases_on `res` >> simp[sax_dispatch_def,AllCaseEqs(),OPTION_BIND_SOME,sax_query_exact] >>
  rw[] >> gvs[] >> metis_tac[]
QED

Theorem sax_dispatch_pick:
  sax_dispatch aliases res = SASPick k <=> res = SOValue SONat k
Proof Cases_on `res` >> simp[sax_dispatch_def] >> BasicProvers.every_case_tac >> simp[]
QED

Definition sax_raw_def:
  sax_raw aliases cells p h =
    sax_dispatch aliases (so_run cells [] (MAP sax_reply h) p)
End

(* A caller resuming a journal must reproduce the same questions, including
   dependent arguments. The rows themselves validate their answers against
   the current view. This structural check can also reject a fabricated
   transcript with the same sequence of answer words. *)
Definition sax_check_def:
  sax_check next pre [] = T /\
  sax_check next pre ((q,a)::xs) =
    (next pre = SASAsk q /\ sax_shape q a /\ sax_check next (pre ++ [(q,a)]) xs)
End

Definition sax_choose_def:
  sax_choose aliases cells p h =
    if sax_check (sax_raw aliases cells p) [] h then sax_raw aliases cells p h else SASRefuse
End

Theorem sax_check_snoc:
  !h pre. sax_check next pre (h ++ [(q,a)]) <=>
    sax_check next pre h /\ next (pre ++ h) = SASAsk q /\ sax_shape q a
Proof
  Induct >> simp[sax_check_def] >> rpt gen_tac >> PairCases_on `h'` >>
  simp[sax_check_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"] >> metis_tac[]
QED

Theorem sax_next_exact:
  sax_choose aliases cells p h = SASAsk q ==>
  (sax_choose aliases cells p (h ++ [(q,sd_read rows q)]) =
   sax_dispatch aliases (so_run cells [] (MAP sax_reply h ++ [(sax_word (sd_read rows q),[])]) p))
Proof
  simp[sax_choose_def,sax_check_snoc,sax_read_shaped,sax_reply_def] >>
  rw[] >> gvs[sax_raw_def,sax_reply_def]
QED

Theorem sax_wrong_question:
  sax_choose aliases cells p h = SASAsk q /\ q <> other ==>
    sax_choose aliases cells p (h ++ [(other,answer)]) = SASRefuse
Proof simp[sax_choose_def,sax_check_snoc] >> rw[] >> gvs[]
QED

Theorem sax_pick_exact:
  sax_choose aliases cells p h = SASPick k <=>
    sax_check (sax_raw aliases cells p) [] h /\ so_run cells [] (MAP sax_reply h) p = SOValue SONat k
Proof simp[sax_choose_def,sax_raw_def] >> rw[] >> simp[sax_dispatch_pick]
QED

(* Replaying the whole source and advancing its suspended lexical tail have
   identical next behavior, including any branch on the observed answer. *)
Theorem sax_cursor:
  sax_choose aliases cells p h = SASAsk q ==>
  ?slot saved ev tail.
    oEL slot aliases = SOME (sdi_method q) /\
    so_run cells [] (MAP sax_reply h) p =
      SORequest slot (sax_dom q) (sax_cod q) (sax_arg q) saved ev tail /\
    sax_choose aliases cells p (h ++ [(q,sd_read rows q)]) =
      sax_dispatch aliases
        (so_run (saved ++ so_leaves (sax_cod q) (sax_word (sd_read rows q))) ev []
          (so_capture 0 (LENGTH ev) 0 tail))
Proof
  strip_tac >>
  `sax_raw aliases cells p h = SASAsk q` by (fs[sax_choose_def] >> BasicProvers.every_case_tac >> gvs[]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE[sax_raw_def,sax_dispatch_ask]) >>
  qexistsl_tac [`slot`,`saved`,`ev`,`tail`] >> asm_rewrite_tac[] >>
  drule sax_next_exact >> disch_then (qspec_then `rows` mp_tac) >>
  fs[so_run_def] >> drule so_resume_request >>
  disch_then (qspecl_then [`sax_word (sd_read rows q)`,`[]`,`[]`] mp_tac) >>
  simp[sax_shape_word,sax_read_shaped]
QED

Theorem sax_requests_bounded:
  !eval cells rows replies p. !i A B arg cs es tail.
    so_run_with eval cells rows replies p = SORequest i A B arg cs es tail ==>
    LENGTH replies < so_depth p
Proof
  recInduct so_run_with_ind >> rpt conj_tac >> rpt gen_tac
  >- (Cases_on `replies` >> simp[so_run_with_def,so_depth_def] >>
      BasicProvers.every_case_tac >> simp[])
  >- (Cases_on `so_read eval cells rows b` >> simp[so_run_with_def,so_depth_def] >>
      Cases_on `x` >> simp[] >> Cases_on `t` >> simp[] >>
      Cases_on `h=0` >> simp[] >> Cases_on `h=1` >> simp[] >>
      rpt strip_tac >> res_tac >> decide_tac) >>
  Cases_on `OPTION_BIND (so_read eval cells rows ts) (so_one A)` >>
  simp[so_run_with_def,so_depth_def] >>
  Cases_on `replies` >> simp[] >> PairCases_on `h` >>
  Cases_on `so_value B h0` >> simp[] >> rpt strip_tac >> res_tac >> gvs[]
QED

Theorem sax_ask_budget:
  sax_choose aliases cells p h = SASAsk q ==> LENGTH h < so_depth p
Proof
  simp[sax_choose_def] >> rw[] >> gvs[sax_raw_def,sax_dispatch_ask,so_run_def] >>
  drule sax_requests_bounded >> simp[]
QED

(* Any suspended honest run has another strictly unspent source request.
   The bound covers refusals too, including a denied in-scope declaration. *)
Theorem sax_complete_budget:
  !n h. so_depth p <= LENGTH h + n ==>
    !q. SND (sas_select n methods rows (sax_choose aliases cells p) h) <> SASNeed q
Proof
  Induct
  >- (simp[sas_select_def] >> gen_tac >> Cases_on `sax_choose aliases cells p h` >>
      simp[sas_zero_def] >> rw[] >> imp_res_tac sax_ask_budget >> decide_tac) >>
  gen_tac >> strip_tac >> simp[sas_select_def] >>
  Cases_on `sax_choose aliases cells p h` >> simp[] >>
  Cases_on `sdi_installed methods s` >> simp[] >>
  Cases_on `sas_select n methods rows (sax_choose aliases cells p) (h ++ [(s,sd_read rows s)])` >>
  first_x_assum (qspec_then `h ++ [(s,sd_read rows s)]` mp_tac) >> simp[] >> decide_tac
QED

Theorem sax_authored_finishes:
  !q. SND (sas_select (so_depth p) methods rows (sax_choose aliases cells p) []) <> SASNeed q
Proof irule sax_complete_budget >> simp[]
QED

Triviality sax_at_pick:
  !n h xs i. sas_select n methods rows choose h = (xs,SASIndex i) ==>
    choose (h ++ xs) = SASPick i
Proof
  Induct
  >- (simp[sas_select_def] >> gen_tac >> Cases_on `choose h` >> simp[sas_zero_def] >> rw[]) >>
  gen_tac >> Cases_on `choose h` >> simp[sas_select_def] >>
  Cases_on `sdi_installed methods s` >> simp[] >>
  Cases_on `sas_select n methods rows choose (h ++ [(s,sd_read rows s)])` >> simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[GSYM APPEND_ASSOC,APPEND]
QED

Theorem sax_selected_source:
  sas_select budget methods rows (sax_choose aliases cells p) [] = (h,SASIndex i) ==>
  sax_check (sax_raw aliases cells p) [] h /\
  so_run cells [] (MAP sax_reply h) p = SOValue SONat i
Proof strip_tac >> drule sax_at_pick >> simp[sax_pick_exact]
QED

(* A completed run is unchanged by any larger dialogue budget. This also
   preserves the exact sequence of dependence-sensitive query arguments. *)
Triviality sax_terminal_stable:
  !n h. (!q. SND (sas_select n methods rows choose h) <> SASNeed q) ==>
    !extra. sas_select (n+extra) methods rows choose h = sas_select n methods rows choose h
Proof
  Induct
  >- (gen_tac >> simp[sas_select_def] >> Cases_on `choose h` >> simp[sas_zero_def] >>
      TRY (gen_tac >> Cases_on `extra` >> simp[sas_select_def,sas_zero_def]) >>
      Cases_on `sdi_installed methods s` >> simp[] >>
      gen_tac >> Cases_on `extra` >> simp[sas_select_def,sas_zero_def]) >>
  gen_tac >> Cases_on `choose h` >> simp[sas_select_def,ADD_CLAUSES] >>
  Cases_on `sdi_installed methods s` >> simp[] >>
  Cases_on `sas_select n methods rows choose (h ++ [(s,sd_read rows s)])` >>
  first_x_assum (qspec_then `h ++ [(s,sd_read rows s)]` mp_tac) >> simp[]
QED

Theorem sax_depth_sufficient:
  so_depth p <= budget ==>
  sas_select budget methods rows (sax_choose aliases cells p) [] =
  sas_select (so_depth p) methods rows (sax_choose aliases cells p) []
Proof
  strip_tac >> `budget = so_depth p + (budget - so_depth p)` by decide_tac >>
  metis_tac[sax_terminal_stable,sax_authored_finishes]
QED
