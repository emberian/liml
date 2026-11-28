Theory derivedQueryLexical
Ancestors
  derivedQueryRenewal derivedQueryRepair frontierReplay scopedOperationProgram list option pair sum

(* OperationProgram.cursor exposes a named operation with its argument. The
   query source fixes a unary signature for that name. Keep both types in
   the received key so an old checkpoint cannot cross a change of signature.
   The callee supplies a typed word and zero evidence rows on this interface.
   An explicit statement or proof citation can be returned as data. *)
Definition dql_step_def:
  dql_step eval SOFault = INL NONE /\
  dql_step eval (SOValue A n) = INL (SOME (A,n)) /\
  dql_step eval (SORequest alias A B arg saved rows tail) =
    if EVERY (λr. LENGTH r = 8) rows then
      INR ((alias,A,B,arg),
           λanswer. if so_value B answer then
             so_run_with eval (saved ++ so_leaves B answer) rows []
                         (so_capture 0 (LENGTH rows) 0 tail)
             else SOFault)
    else INL NONE
End

Definition dql_answers_def:
  dql_answers tape = MAP (λ(q,a). (a,[]:num list list)) tape
End

(* The cached cursor takes the same lexical transition as replaying the
   complete input history against the source. *)
Theorem dql_one:
  af_next (dql_step eval) (so_run_with eval cells rows history p) key a = SOME v ==>
    so_run_with eval cells rows (history ++ [(a,[])]) p = v
Proof
  Cases_on `so_run_with eval cells rows history p` >> simp[dql_step_def,af_next_def] >>
  rename1 `so_run_with eval cells rows history p = SORequest alias A B arg saved bank body` >>
  Cases_on `EVERY (λr. LENGTH r = 8) bank` >> simp[] >>
  Cases_on `(alias,A,B,arg) = key` >> simp[] >>
  strip_tac >> gvs[] >>
  drule so_resume_request >> disch_then (qspecl_then [`a`,`[]`,`[]`] mp_tac) >> simp[]
QED

Theorem dql_follow:
  !tape history v.
    af_control (dql_step eval) (so_run_with eval cells rows history p) tape = SOME v ==>
      so_run_with eval cells rows (history ++ dql_answers tape) p = v
Proof
  Induct >- simp[dql_answers_def,af_control_def] >>
  rpt gen_tac >> Cases_on `h` >> rename1 `(h0,h1)::tape` >> simp[af_control_def] >>
  Cases_on `af_next (dql_step eval) (so_run_with eval cells rows history p) h0 h1` >>
  simp[] >> strip_tac >> imp_res_tac dql_one >>
  qpat_x_assum `!his v. _` (qspecl_then [`history ++ [(h1,[])]`,`v`] mp_tac) >>
  simp[dql_answers_def] >> pure_rewrite_tac[GSYM APPEND_ASSOC,APPEND] >> simp[]
QED

Theorem dql_repaired_source:
  dq_links (dql_step eval) (so_run_with eval cells rows [] p) cache /\
  dq_repair (dql_step eval) db (so_run_with eval cells rows [] p) n cache = (t,u) ==>
    so_run_with eval cells rows (dql_answers t) p = u /\ af_valid db t
Proof
  strip_tac >>
  `af_run (dql_step eval) db (so_run_with eval cells rows [] p) t u` by
    metis_tac[dq_repair_fresh,af_walk_sound] >>
  gvs[af_run_def] >> drule dql_follow >> simp[]
QED
