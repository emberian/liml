Theory frontierObservation
Ancestors
  frontierReplay frontierPasting frontierClosure alist list pair option sum

(* An observer at a named port is itself an adaptive resident. A finite
   primitive tape certifies an answer when it reaches a returning state.
   The semantic oracle below is partial; checking a supplied tape only
   traverses that tape, even for a cyclic or indefinitely waiting observer. *)
Definition fo_certificate_def:
  fo_certificate p s t a <=>
    ?u. af_control p s t = SOME u /\ p u = INL a
End

Definition fo_terminal_def:
  fo_terminal p db s t a <=>
    fo_certificate p s t a /\ fp_supports db t
End

Theorem fo_terminal_run:
  fo_terminal p db s t a <=> ?u. af_run p db s t u /\ p u = INL a
Proof
  simp[fo_terminal_def,fo_certificate_def,af_run_def,af_valid_mem,fp_supports_def] >>
  metis_tac[]
QED

Theorem fo_empty[simp]:
  fo_terminal p db s [] a <=> p s = INL a
Proof
  simp[fo_terminal_def,fo_certificate_def,fp_supports_def,af_control_def]
QED

Theorem fo_cons:
  fo_terminal p db s ((q,b)::t) a <=>
  ?k. p s = INR (q,k) /\ db q = SOME b /\ fo_terminal p db (k b) t a
Proof
  simp[fo_terminal_run,af_run_cons,af_next_def] >>
  Cases_on `p s` >> simp[] >> Cases_on `y` >> simp[] >> metis_tac[]
QED

Theorem fo_unique:
  !t t' s a b. fo_terminal p db s t a /\ fo_terminal p db s t' b ==>
                t = t' /\ a = b
Proof
  Induct
  >- (Cases >- (simp[] >> metis_tac[INL_11]) >> Cases_on `h` >> simp[fo_cons] >> metis_tac[sum_distinct]) >>
  Cases_on `h` >> Cases >- (simp[fo_cons] >> metis_tac[sum_distinct]) >>
  Cases_on `h` >> simp[fo_cons] >>
  metis_tac[INR_11,PAIR_EQ,SOME_11]
QED

Definition fo_answer_def:
  fo_answer p db s =
    if ?a t. fo_terminal p db s t a then SOME (@a. ?t. fo_terminal p db s t a)
    else NONE
End

Theorem fo_answer_some:
  fo_answer p db s = SOME a <=> ?t. fo_terminal p db s t a
Proof
  rw[fo_answer_def] >> metis_tac[SELECT_AX,fo_unique]
QED

Definition fo_port_def:
  fo_port obs entry db i q = fo_answer (obs i q) db (entry i q)
End

Definition fo_called_def:
  fo_called active log (i,q,a) <=> active i /\ MEM (q,a) (log i)
End

Definition fo_issued_def:
  fo_issued obs entry (i,q,a) t <=>
    fo_certificate (obs i q) (entry i q) t a
End

(* Auditing the shared cut can be done once at the primitive layer. This
   exact criterion also checks local machine control; the same answer
   on a tape for a different pending request cannot stand in for it. *)
Theorem fo_pinned:
  (?db. !i q a. active i /\ MEM (q,a) (log i) ==>
       fo_terminal (obs i q) db (entry i q) (pieces (i,q,a)) a) <=>
  (!row. fo_called active log row ==> fo_issued obs entry row (pieces row)) /\
  fp_compatible (fo_called active log) pieces
Proof
  pure_rewrite_tac[GSYM fp_effective] >>
  simp[FORALL_PROD,fo_called_def,fo_issued_def,fo_terminal_def] >>
  metis_tac[]
QED

Theorem fo_on_cut:
  (!i. active i ==> af_valid (fo_port obs entry db i) (log i)) <=>
  ?pieces. !i q a. active i /\ MEM (q,a) (log i) ==>
     fo_terminal (obs i q) db (entry i q) (pieces (i,q,a)) a
Proof
  simp[af_valid_mem,fo_port_def,fo_answer_some] >>
  eq_tac >-
    (strip_tac >> qexists_tac `\(i,q,a). @t. fo_terminal (obs i q) db (entry i q) t a` >>
     simp[] >> metis_tac[SELECT_AX]) >>
  metis_tac[]
QED

(* The local tape incl. local source/return remains fixed. Internal
   observations may be reconstructed by different histories. Choices of
   those histories have to admit one joint primitive evidence environment. *)
Theorem fo_shared_rehydration:
  (?db. !i. active i ==> af_run (program i) (fo_port obs entry db i)
                              (start i) (log i) (stop i)) <=>
  (!i. active i ==> af_control (program i) (start i) (log i) = SOME (stop i)) /\
  ?pieces. (!row. fo_called active log row ==> fo_issued obs entry row (pieces row)) /\
           fp_compatible (fo_called active log) pieces
Proof
  pure_rewrite_tac[GSYM fo_pinned] >>
  simp[af_run_def] >> metis_tac[fo_on_cut]
QED

Theorem fo_projected_replay:
  (?cut. !i. active i ==> af_run (program i) (fp_project addr view cut i)
                              (start i) (log i) (stop i)) <=>
  (!i. active i ==> af_control (program i) (start i) (log i) = SOME (stop i)) /\
  (!z. fp_reached active addr log z ==> ?x. fp_witness active addr view log z x)
Proof
  pure_rewrite_tac[GSYM fp_chart_pasting] >>
  simp[af_run_def,fp_supports_def,af_valid_mem] >> metis_tac[]
QED

(* A finite roster makes the constraint on the joint primitive tapes an
   executable check under the cluster's Horn laws and denial clauses. *)
Definition fo_roster_def:
  fo_roster members log = FLAT (MAP (\i. MAP (\(q,a). (i,q,a)) (log i)) members)
End

Theorem fo_members:
  MEM (i,q,a) (fo_roster members log) <=> MEM i members /\ MEM (q,a) (log i)
Proof
  simp[fo_roster_def,MEM_FLAT,MEM_MAP,EXISTS_PROD] >> eq_tac
  >- (rw[] >> gvs[MEM_MAP,EXISTS_PROD]) >>
  rw[] >> qexists_tac `MAP (λ(q,a). (i,q,a)) (log i)` >>
  simp[MEM_MAP,EXISTS_PROD] >> metis_tac[]
QED

Definition fo_footprint_def:
  fo_footprint members log pieces = FLAT (MAP pieces (fo_roster members log))
End

Theorem fo_holds:
  EVERY (fc_held db) (fo_footprint members log pieces) <=>
  !i q a. MEM i members /\ MEM (q,a) (log i) ==> fp_supports db (pieces (i,q,a))
Proof
  pure_rewrite_tac[fo_footprint_def,EVERY_FLAT,EVERY_MAP] >>
  simp[EVERY_MEM,FORALL_PROD,fo_members,fp_supports_def,fc_held_def] >>
  metis_tac[]
QED

Triviality fo_outer:
  (!i. MEM i members ==> af_run (program i) (fo_port obs entry db i)
                           (start i) (log i) (stop i)) <=>
  (!i. MEM i members ==> af_control (program i) (start i) (log i) = SOME (stop i)) /\
  ?pieces. !i q a. MEM i members /\ MEM (q,a) (log i) ==>
      fo_terminal (obs i q) db (entry i q) (pieces (i,q,a)) a
Proof
  pure_rewrite_tac[GSYM (BETA_RULE (Q.INST [`active` |-> `\i. MEM i members`] fo_on_cut))] >>
  simp[af_run_def] >> metis_tac[]
QED

Theorem fo_lawful_rehydration:
  (?db. fc_legal laws denials db /\
        !i. MEM i members ==> af_run (program i) (fo_port obs entry db i)
                           (start i) (log i) (stop i)) <=>
  (!i. MEM i members ==> af_control (program i) (start i) (log i) = SOME (stop i)) /\
  ?pieces. (!i q a. MEM i members /\ MEM (q,a) (log i) ==>
                    fo_certificate (obs i q) (entry i q) (pieces (i,q,a)) a) /\
           fc_accept laws denials (fo_footprint members log pieces)
Proof
  pure_rewrite_tac[GSYM fc_extension_exact] >>
  simp[fo_holds,fo_outer,fo_terminal_def] >> metis_tac[]
QED

Theorem fo_checked_cut:
  (!i. MEM i members ==> af_control (program i) (start i) (log i) = SOME (stop i)) /\
  (!i q a. MEM i members /\ MEM (q,a) (log i) ==>
           fo_certificate (obs i q) (entry i q) (pieces (i,q,a)) a) /\
  fc_accept laws denials (fo_footprint members log pieces) ==>
  let db = ALOOKUP (fc_close laws (fo_footprint members log pieces)) in
  fc_legal laws denials db /\
  !i. MEM i members ==> af_run (program i) (fo_port obs entry db i)
                           (start i) (log i) (stop i)
Proof
  simp[LET_THM,fo_outer,fo_terminal_def] >>
  metis_tac[fc_construct,fo_holds]
QED

(* Point projections are resident observers that ask once, then return the
   appropriate component. Thus an arbitrary earlier observer may itself
   be used as a database for a further observation layer. *)
Datatype:
  fo_probe = FOStart | FOSeen 'a
End

Definition fo_read_def:
  fo_read q f FOStart = INR (q,\a. FOSeen (f a)) /\
  fo_read q f (FOSeen v) = INL v
End

Triviality fo_seen:
  fo_terminal (fo_read q f) db (FOSeen a) t b <=> t = [] /\ a = b
Proof
  Cases_on `t` >> simp[fo_read_def] >> Cases_on `h` >> simp[fo_cons,fo_read_def]
QED

Theorem fo_one_read:
  fo_terminal (fo_read q f) db FOStart t b <=>
  ?a. db q = SOME a /\ t = [(q,a)] /\ b = f a
Proof
  Cases_on `t` >> simp[fo_read_def] >> Cases_on `h` >>
  simp[fo_cons,fo_read_def,fo_seen] >> metis_tac[]
QED

Theorem fo_read_is_project:
  fo_answer (fo_read q f) db FOStart = OPTION_MAP f (db q)
Proof
  Cases_on `db q` >> simp[] >>
  Cases_on `fo_answer (fo_read q f) db FOStart` >> simp[] >>
  metis_tac[fo_answer_some,fo_one_read,SOME_11,NOT_SOME_NONE]
QED
