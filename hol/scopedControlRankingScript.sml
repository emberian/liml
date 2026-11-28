Theory scopedControlRanking
Ancestors scopedControlPolicy scopedControlMenu scopedObserverRanking scopedInteractionGate
          scopedOperationProgram numpair list arithmetic pair

(* An eligible row retains its own command. Distinct request sites may
   compete for the same ground; each catalog name and Resume have their
   own class regardless of the numeric values used in other classes. *)
Definition scr_key_def:
  scr_key (SIGAsk id (r,q,w)) = (0n,npair r q,w) /\
  scr_key (SIGGrow name edition) = (1n,name,0n) /\
  scr_key SIGStep = (2n,0n,0n)
End

Theorem scr_key_classes[simp]:
  (scr_key (SIGAsk i (r,q,w)) = scr_key (SIGAsk i' (r',q',w')) <=>
   r = r' /\ q = q' /\ w = w') /\
  (scr_key (SIGGrow n e) = scr_key (SIGGrow n' e') <=> n = n') /\
  scr_key (SIGAsk i (r,q,w)) <> scr_key (SIGGrow n e) /\
  scr_key (SIGAsk i (r,q,w)) <> scr_key SIGStep /\ scr_key (SIGGrow n e) <> scr_key SIGStep
Proof simp[scr_key_def]
QED

Definition scr_name_def:
  scr_name (SIGRequest id) = npair 0 id /\
  scr_name (SIGAdopt name) = npair 1 name /\
  scr_name SIGResume = npair 2 0
End

Definition scr_entry_def:
  scr_entry (p,i,c,e) =
    <| sor_priority := p; sor_index := i; sor_site := scr_name c; sor_ground := scr_key e |>
End

Definition scr_emit_def:
  scr_emit x =
    if nfst x.sor_site = 0 then SIGRequest (nsnd x.sor_site)
    else if nfst x.sor_site = 1 then SIGAdopt (nsnd x.sor_site) else SIGResume
End

Theorem scr_emit_entry[simp]:
  scr_emit (scr_entry (p,i,c,e)) = c
Proof Cases_on `c` >> simp[scr_entry_def,scr_emit_def,scr_name_def]
QED

(* Reuse the site ranker's (priority, original ordinal) ordering and its
   one-representative-per-ground pass at these disjoint keys. *)
Definition scr_rank_def:
  scr_rank scored = sor_rank (MAP scr_entry scored)
End

Theorem scr_singleton[simp]:
  scr_rank [(p,i,c,e)] = [scr_entry (p,i,c,e)]
Proof simp[scr_rank_def,sor_rank_def,sortingTheory.QSORT3_DEF,sortingTheory.PART3_DEF,sor_first_def]
QED

Theorem scr_rank_source:
  MEM x (scr_rank scored) ==> ?p i c e. MEM (p,i,c,e) scored /\ x = scr_entry (p,i,c,e)
Proof
  simp[scr_rank_def] >> strip_tac >> drule sor_rank_member >>
  simp[MEM_MAP,PULL_EXISTS,EXISTS_PROD] >> metis_tac[]
QED

Theorem scr_rank_coverage:
  MEM k (MAP (λx. x.sor_ground) (scr_rank scored)) <=>
    ?p i c e. MEM (p,i,c,e) scored /\ k = scr_key e
Proof
  rewrite_tac[scr_rank_def,sor_rank_coverage] >> simp[MEM_MAP,EXISTS_PROD,scr_entry_def,PULL_EXISTS] >> metis_tac[]
QED

Theorem scr_rank_distinct:
  ALL_DISTINCT (MAP (λx. x.sor_ground) (scr_rank scored))
Proof simp[scr_rank_def,sor_rank_distinct]
QED

Triviality scr_entries_indices:
  !scored. MAP (λx. x.sor_index) (MAP scr_entry scored) = MAP (FST o SND) scored
Proof
  Induct >> simp[FORALL_PROD,scr_entry_def]
QED

Theorem scr_winner:
  ALL_DISTINCT (MAP (FST o SND) scored) /\ MEM (p,i,c,e) scored ==>
  (MEM (scr_entry (p,i,c,e)) (scr_rank scored) <=>
    !pr j d f. MEM (pr,j,d,f) scored /\ scr_key f = scr_key e ==>
        p < pr \/ (p = pr /\ i <= j))
Proof
  strip_tac >>
  `ALL_DISTINCT (MAP (λx. x.sor_index) (MAP scr_entry scored))` by simp[scr_entries_indices] >>
  simp[scr_rank_def,sor_rank_exact] >>
  `MEM (scr_entry (p,i,c,e)) (MAP scr_entry scored)` by (simp[MEM_MAP] >> metis_tac[]) >>
  simp[MEM_MAP,PULL_EXISTS,FORALL_PROD,scr_entry_def,sor_le_def] >> metis_tac[]
QED

Theorem scr_head:
  scr_rank scored = x::rest ==>
  (?p i e. MEM (p,i,scr_emit x,e) scored /\ p = x.sor_priority /\ i = x.sor_index) /\
  !pr j d f. MEM (pr,j,d,f) scored ==>
     x.sor_priority < pr \/ (x.sor_priority = pr /\ x.sor_index <= j)
Proof
  strip_tac >>
  `MEM x (scr_rank scored)` by simp[] >>
  drule scr_rank_source >> strip_tac >> gvs[] >>
  conj_tac >- (simp[scr_entry_def] >> metis_tac[]) >>
  fs[scr_rank_def] >> drule sor_rank_head_minimum >>
  simp[MEM_MAP,PULL_EXISTS,FORALL_PROD,scr_entry_def,sor_le_def] >> metis_tac[]
QED

(* A resident whose only eligible control is c emits exactly that label
   on its first turn, including when several sites share another effect. *)
Theorem scr_unique_head:
  (?p i e. MEM (p,i,c,e) scored) /\
  (!p i d f. MEM (p,i,d,f) scored ==> d = c) ==>
  ?rest. MAP scr_emit (scr_rank scored) = c::rest
Proof
  strip_tac >>
  `MEM (scr_key e) (MAP (λx. x.sor_ground) (scr_rank scored))` by
      (simp[scr_rank_coverage] >> metis_tac[]) >>
  Cases_on `scr_rank scored` >> fs[] >>
  `MEM h (scr_rank scored)` by simp[] >>
  drule scr_rank_source >> strip_tac >> gvs[] >> metis_tac[]
QED

Theorem scr_entry_fields[simp]:
  (scr_entry (p,i,c,e)).sor_priority = p /\
  (scr_entry (p,i,c,e)).sor_index = i /\
  (scr_entry (p,i,c,e)).sor_ground = scr_key e
Proof simp[scr_entry_def]
QED

Theorem scr_only_command:
  (?p i e. MEM (p,i,c,e) scored) /\
  (!p i d f. MEM (p,i,d,f) scored ==> d = c /\ scr_key f = k) ==>
  MAP scr_emit (scr_rank scored) = [c]
Proof
  strip_tac >>
  `?rest. MAP scr_emit (scr_rank scored) = c::rest` by metis_tac[scr_unique_head] >>
  `!x. MEM x (scr_rank scored) ==> x.sor_ground = k` by
    (gen_tac >> strip_tac >> drule scr_rank_source >> strip_tac >> gvs[] >> metis_tac[]) >>
  mp_tac (Q.SPEC `scored` (GEN_ALL scr_rank_distinct)) >>
  Cases_on `scr_rank scored` >> gvs[] >> Cases_on `t` >> gvs[] >> metis_tac[MEM]
QED

Theorem scr_emits_exact:
  scp_candidates eval policy ed slots missing catalog row journal = SOME scored /\
  MEM x (scr_rank scored) ==>
  ?e. MEM (x.sor_index,scr_emit x,e) (scm_menu ed (SFWait slots missing) catalog) /\
      sig_select ed (SFWait slots missing) catalog (scr_emit x) = SOME e /\
      scr_key e = x.sor_ground /\
      so_run_with eval (scp_coords ed slots missing catalog row (x.sor_index,scr_emit x,e))
          (row::journal) [] policy = SOValue (SOPair SOBool SONat) (npair 1 x.sor_priority)
Proof
  strip_tac >> drule scr_rank_source >> strip_tac >> gvs[] >>
  imp_res_tac scp_candidates_exact >> metis_tac[scm_menu_member]
QED

Theorem scr_authored_winner:
  scp_candidates eval policy ed slots missing catalog row journal = SOME scored /\
  MEM (p,i,c,e) scored ==>
  (MEM (scr_entry (p,i,c,e)) (scr_rank scored) <=>
     !pr j d f. MEM (j,d,f) (scm_menu ed (SFWait slots missing) catalog) /\
       scr_key f = scr_key e /\
       so_run_with eval (scp_coords ed slots missing catalog row (j,d,f))
           (row::journal) [] policy = SOValue (SOPair SOBool SONat) (npair 1 pr) ==>
       p < pr \/ (p = pr /\ i <= j))
Proof
  strip_tac >> imp_res_tac scp_candidates_ordinals >>
  simp[scr_winner] >> metis_tac[scp_candidates_exact]
QED

Definition scr_commands_def:
  scr_commands eval policy ed slots missing catalog row journal =
    OPTION_MAP (MAP scr_emit o scr_rank)
      (scp_candidates eval policy ed slots missing catalog row journal)
End

Triviality scr_no_commands:
  (!p i c e. ~MEM (p,i,c,e) scored) ==> MAP scr_emit (scr_rank scored) = []
Proof
  Cases_on `scored` >> simp[scr_rank_def,sor_rank_def,sortingTheory.QSORT3_DEF,sor_first_def] >>
  PairCases_on `h` >> metis_tac[]
QED

(* The complete emitted sequences for two executable control policies.
   A named edition must be in the receiver's finite extension catalog. *)
Theorem scr_paid_resume:
  scr_commands so_terms scp_paid_policy ed slots missing catalog row journal =
    SOME (if missing = [] then [SIGResume] else [])
Proof
  `?scored. scp_candidates so_terms scp_paid_policy ed slots missing catalog row journal =
            SOME scored` by metis_tac[scp_rules_total,optionTheory.IS_SOME_EXISTS] >>
  simp[scr_commands_def] >> Cases_on `missing = []` >> asm_rewrite_tac[]
  >- (irule (Q.INST [`k` |-> `scr_key SIGStep`] scr_only_command) >>
      metis_tac[scp_paid_picks]) >>
  irule scr_no_commands >> metis_tac[scp_paid_picks]
QED

Theorem scr_named_adoption:
  ALL_DISTINCT (MAP FST catalog) ==>
  scr_commands so_terms (scp_named_policy name) ed slots missing catalog row journal =
    SOME (if ?j target. j < LENGTH catalog /\ EL j catalog = (name,target) /\ sf_extends ed target
          then [SIGAdopt name] else [])
Proof
  strip_tac >>
  `?scored. scp_candidates so_terms (scp_named_policy name) ed slots missing catalog row journal =
            SOME scored` by metis_tac[scp_rules_total,optionTheory.IS_SOME_EXISTS] >>
  simp[scr_commands_def] >>
  Cases_on `?j target. j < LENGTH catalog /\ EL j catalog = (name,target) /\ sf_extends ed target` >> asm_rewrite_tac[]
  >- (irule (Q.INST [`k` |-> `(1n,name,0n)`] scr_only_command) >>
      metis_tac[scp_named_picks,scr_key_def]) >>
  irule scr_no_commands >> metis_tac[scp_named_picks]
QED
