Theory interactionResidentProtocol
Ancestors interactionResident interactionResidentSourceJournal interactionResidentInstall
          alist option list pair

(* One public world may admit several complete offers. Select only the
   offer made by this resident, preserving its branch order. *)
Definition rrp_select_def:
  rrp_select (pub:((rr_port # num list) list) list) w port =
    OPTION_BIND (oEL w pub) (λchoices. ALOOKUP choices port)
End
Definition rrp_exposes_def:
  rrp_exposes pub w port <=> IS_SOME (rrp_select pub w port)
End
Definition rrp_arms_def:
  rrp_arms (RRPort name event arms) = arms
End
Definition rrp_lookup_def:
  rrp_lookup [] ws tag = (NONE:(num # num) option) /\
  rrp_lookup ((k,a)::arms) [] tag = NONE /\
  rrp_lookup ((k,a)::arms) (w::ws) tag =
    if k = tag then SOME (a,w) else rrp_lookup arms ws tag
End
Definition rrp_next_def:
  rrp_next pub w port (RRMsg expect tag fields) =
    if expect <> port then NONE else
    OPTION_BIND (rrp_select pub w port) (λws.
      OPTION_BIND (rrp_lookup (rrp_arms port) ws tag) (λ(a,q).
        if LENGTH fields = a then SOME q else NONE))
End

(* Ordered zip rejects any mismatch in the number of public destinations.
   Each edge needs a certificate pair for its actual successor controls. *)
Definition rrp_edges_def:
  (rrp_edges rel ([]:(num # num # num) list) ws <=> ws = []) /\
  (rrp_edges rel ((k,a,p)::es) [] <=> F) /\
  (rrp_edges rel ((k,a,p)::es) (w::ws) <=>
    MEM (p,w) rel /\ rrp_edges rel es ws)
End
Definition rrp_row_def:
  rrp_row rel (RRNode name event es) ws <=> rrp_edges rel es ws
End
Definition rrp_check_def:
  rrp_check c pub rel (pc,w) <=>
    case oEL pc c of NONE => F | SOME n =>
    case rrp_select pub w (rr_signature n) of NONE => F | SOME ws => rrp_row rel n ws
End
Definition rrp_cert_def:
  rrp_cert c pub rel pc w <=> MEM (pc,w) rel /\ EVERY (rrp_check c pub rel) rel
End
Definition rrp_agrees_def:
  rrp_agrees c pub rel <=>
    !pc w. MEM (pc,w) rel ==> ?port.
      rr_offer c pc = SOME port /\ rrp_exposes pub w port /\
      !msg. OPTREL (λp q. MEM (p,q) rel)
        (rr_advance c pc msg) (rrp_next pub w port msg)
End

Triviality rrp_lookup_related:
  !es ws. rrp_edges rel es ws ==> !tag.
    OPTREL (λ(a,p) (b,w). a = b /\ MEM (p,w) rel)
      (ALOOKUP es tag) (rrp_lookup (MAP (λ(k,a,p). (k,a)) es) ws tag)
Proof
  Induct >- simp[rrp_edges_def,rrp_lookup_def,ALOOKUP_def] >>
  gen_tac >> PairCases_on `h` >> Cases_on `ws` >> simp[rrp_edges_def,rrp_lookup_def,ALOOKUP_def] >>
  rpt strip_tac >> IF_CASES_TAC >> gvs[]
QED

Triviality rrp_step_related:
  oEL pc c = SOME n /\ rrp_select pub w (rr_signature n) = SOME ws /\ rrp_row rel n ws ==>
  !msg. OPTREL (λp q. MEM (p,q) rel) (rr_advance c pc msg) (rrp_next pub w (rr_signature n) msg)
Proof
  Cases_on `n` >> simp[rrp_row_def] >> strip_tac >>
  gen_tac >> Cases_on `msg` >>
  simp[rr_advance_def,rr_reply_def,rrp_next_def] >>
  Cases_on `r = rr_signature (RRNode n' b l)` >> simp[] >>
  drule rrp_lookup_related >> disch_then (qspec_then `n` mp_tac) >>
  Cases_on `ALOOKUP l n` >> Cases_on `rrp_lookup (MAP (λ(k,a,p). (k,a)) l) ws n` >>
  simp[rr_signature_def,rrp_arms_def,FORALL_PROD] >>
  PairCases_on `x` >> PairCases_on `x'` >> simp[] >> rw[] >> simp[]
QED

Theorem rrp_cert_sound:
  rrp_cert c pub rel start world ==> rrp_agrees c pub rel
Proof
  simp[rrp_cert_def,rrp_agrees_def,EVERY_MEM] >> rpt strip_tac >>
  first_x_assum (qspec_then `(pc,w)` mp_tac) >> simp[rrp_check_def] >>
  Cases_on `oEL pc c` >> simp[] >> Cases_on `rrp_select pub w (rr_signature x)` >> simp[] >>
  rpt strip_tac >> qexists_tac `rr_signature x` >> simp[rr_offer_def,rrp_exposes_def] >>
  metis_tac[rrp_step_related]
QED

(* The resident records the offer that it actually displayed, even when the
   next message quotes another offer and is refused. A public world can allow
   several displays. Its own replay consumes this log without the resident. *)
Definition rrp_record_def:
  rrp_record code pc [] = [] /\
  rrp_record code pc (m::ms) =
    case rr_offer code pc of NONE => [] | SOME port =>
      (port,m) :: case rr_advance code pc m of NONE => [] | SOME q => rrp_record code q ms
End

Definition rrp_public_trace_def:
  rrp_public_trace pub w [] = SOME (w,[]) /\
  rrp_public_trace pub w ((port,m)::ms) =
    case rrp_next pub w port m of NONE => NONE | SOME v =>
      case rrp_public_trace pub v ms of NONE => NONE | SOME (u,rows) =>
        SOME (u,(w,port,m)::rows)
End

Definition rrp_rows_def:
  rrp_rows code pub rel (pc,m:rr_msg) (w,port,n) <=>
    MEM (pc,w) rel /\ rr_offer code pc = SOME port /\ rrp_exposes pub w port /\ m = n
End

Definition rrp_results_def:
  rrp_results code pub rel (pc,rows) (w,publicRows) <=>
    MEM (pc,w) rel /\ (?port. rr_offer code pc = SOME port /\ rrp_exposes pub w port) /\
    LIST_REL (rrp_rows code pub rel) rows publicRows
End

Triviality rrp_add_row:
  OPTREL (rrp_results code pub rel) source public /\
  rrp_rows code pub rel row entry ==>
  OPTREL (rrp_results code pub rel)
    (case source of NONE => NONE | SOME (u,rows) => SOME (u,row::rows))
    (case public of NONE => NONE | SOME (v,entries) => SOME (v,entry::entries))
Proof
  Cases_on `source` >> Cases_on `public` >> simp[] >>
  PairCases_on `x` >> PairCases_on `x'` >> simp[rrp_results_def]
QED

Theorem rrp_agrees_trace:
  !tape pc w. rrp_agrees code pub rel /\ MEM (pc,w) rel ==>
    OPTREL (rrp_results code pub rel)
      (rrj_trace (rr_advance code) pc tape)
      (rrp_public_trace pub w (rrp_record code pc tape))
Proof
  Induct
  >- (simp[rrp_record_def,rrj_trace_def,rrp_public_trace_def,rrp_results_def] >>
      metis_tac[rrp_agrees_def]) >>
  rpt strip_tac >>
  `?port. rr_offer code pc = SOME port /\ rrp_exposes pub w port /\
    OPTREL (λp q. MEM (p,q) rel) (rr_advance code pc h) (rrp_next pub w port h)`
    by metis_tac[rrp_agrees_def] >>
  Cases_on `rr_advance code pc h` >> Cases_on `rrp_next pub w port h` >>
  gvs[rrp_record_def,rrj_trace_def,rrp_public_trace_def] >>
  irule rrp_add_row >> simp[rrp_rows_def]
QED

(* Empty conversations check the displayed offer at each related control.
   A singleton then checks either refusal or the actual successor pair. *)
Theorem rrp_agrees_iff_traces:
  rrp_agrees code pub rel <=>
    !tape pc w. MEM (pc,w) rel ==>
      OPTREL (rrp_results code pub rel)
        (rrj_trace (rr_advance code) pc tape)
        (rrp_public_trace pub w (rrp_record code pc tape))
Proof
  eq_tac >- metis_tac[rrp_agrees_trace] >>
  strip_tac >> simp[rrp_agrees_def] >> rpt strip_tac >>
  `?port. rr_offer code pc = SOME port /\ rrp_exposes pub w port` by
    (qpat_x_assum `!tape pc w. _` (qspecl_then [`[]`,`pc`,`w`] mp_tac) >>
     simp[rrj_trace_def,rrp_public_trace_def,rrp_record_def,rrp_results_def]) >>
  qexists_tac `port` >> simp[] >> gen_tac >>
  qpat_x_assum `!tape pc w. _` (qspecl_then [`[msg]`,`pc`,`w`] mp_tac) >>
  Cases_on `rr_advance code pc msg` >> Cases_on `rrp_next pub w port msg` >>
  simp[rrj_trace_def,rrp_record_def,rrp_public_trace_def,rrp_results_def]
QED

(* Only a prepared replacement has a new language to check. The public world
   belongs to the receiving cut. The private initial point for this check
   is the address returned by the donor's replay. UNIV can be used for the
   independent menu restriction in rri_decide on a protocol-only socket. *)
Definition rrp_gate_def:
  rrp_gate pub world rel (status, replacement) =
    case replacement of
      NONE => (status,NONE)
    | SOME (donor,flat,pc) =>
        if rrp_cert flat pub rel pc world then (status,replacement)
        else (RRIContract,NONE)
End

Theorem rrp_gate_success:
  rrp_gate pub w rel prepared = (RRICommitted,SOME (donor,flat,pc)) <=>
    prepared = (RRICommitted,SOME (donor,flat,pc)) /\ rrp_cert flat pub rel pc w
Proof
  Cases_on `prepared` >> Cases_on `r` >> simp[rrp_gate_def] >>
  PairCases_on `x` >> simp[rrp_gate_def] >> rw[] >> metis_tac[]
QED

Theorem rrp_gate_keeps_old:
  (rrp_gate pub w rel (st,NONE) = (st,NONE)) /\
  (~rrp_cert flat pub rel pc w ==>
    rri_commit old (rrp_gate pub w rel (RRICommitted,SOME (donor,flat,pc))) = old)
Proof simp[rrp_gate_def,rri_commit_def]
QED

Theorem rrp_installed_future:
  rrp_gate pub w rel
    (rri_decide current target menu grant (c,ws,e,past,pc,port,declared)) =
      (RRICommitted,SOME ((c,ws,e,past,pc,port,declared),flat,pc)) ==>
  current = target /\
  (?allowed. grant = SOME (RRIAllow (current,(c,ws,e,past,pc,port,declared)) allowed) /\
     rr_install c ws = SOME flat /\
     rrt_audit flat (rrc_entry e ws) allowed past = RRTDone pc /\
     rr_offer flat pc = SOME port) /\
  !future. OPTREL (rrp_results flat pub rel)
     (rrj_trace (rr_advance flat) pc future)
     (rrp_public_trace pub w (rrp_record flat pc future))
Proof
  simp[rrp_gate_success,rri_commit_exact] >> rpt strip_tac >> gvs[] >>
  metis_tac[rrp_cert_sound,rrp_cert_def,rrp_agrees_trace]
QED

(* A displayed offer absent after a particular exchange defeats every
   certificate at the starting pair, including when the initial offer fits. *)
Theorem rrp_reachable_missing_offer:
  rrj_trace (rr_advance c) pc tape = SOME (q,rows) /\
  rrp_public_trace pub w (rrp_record c pc tape) = SOME (v,observed) /\
  rr_offer c q = SOME port /\ ~rrp_exposes pub v port ==>
  !rel. ~rrp_cert c pub rel pc w
Proof
  rpt strip_tac >>
  `rrp_agrees c pub rel /\ MEM (pc,w) rel` by metis_tac[rrp_cert_sound,rrp_cert_def] >>
  drule_all rrp_agrees_trace >> disch_then (qspec_then `tape` mp_tac) >>
  simp[rrp_results_def]
QED
(* Each numeric field vector has a witness at every declared arity. Distinct
   tags ensure that every listed edge is reachable at its own row. *)
Triviality rrp_edges_from_matches:
  !es ws. LENGTH es = LENGTH ws /\ ALL_DISTINCT (MAP FST es) /\
    (!tag a p w. ALOOKUP es tag = SOME (a,p) /\
      rrp_lookup (MAP (λ(k,a,p). (k,a)) es) ws tag = SOME (a,w) ==> MEM (p,w) rel) ==>
    rrp_edges rel es ws
Proof
  Induct >- simp[rrp_edges_def] >>
  gen_tac >> PairCases_on `h` >> Cases_on `ws` >> simp[rrp_edges_def] >>
  strip_tac >> conj_tac
  >- (qpat_x_assum `!tag a p w. _` (qspecl_then [`h0`,`h1`,`h2`,`h`] mp_tac) >>
      simp[ALOOKUP_def,rrp_lookup_def]) >>
  first_x_assum irule >> simp[] >> rpt strip_tac >>
  `tag <> h0` by (strip_tac >> gvs[] >> metis_tac[ALOOKUP_NONE,NOT_SOME_NONE]) >>
  qpat_x_assum `!tag a p w. _` (qspecl_then [`tag`,`a`,`p`,`w`] mp_tac) >>
  simp[ALOOKUP_def,rrp_lookup_def]
QED

Definition rrp_ports_sized_def:
  rrp_ports_sized pub <=> !w port ws. rrp_select pub w port = SOME ws ==>
                                      LENGTH (rrp_arms port) = LENGTH ws
End

Triviality rrp_agrees_row:
  rrp_agrees code pub rel /\ MEM (pc,w) rel /\
  oEL pc code = SOME (RRNode name event es) /\ ALL_DISTINCT (MAP FST es) /\
  rrp_ports_sized pub ==>
  rrp_check code pub rel (pc,w)
Proof
  strip_tac >>
  qabbrev_tac `port = rr_signature (RRNode name event es)` >>
  `rr_offer code pc = SOME port` by simp[rr_offer_def,Abbr`port`] >>
  `rrp_exposes pub w port /\ !m. OPTREL (λp q. MEM (p,q) rel)
    (rr_advance code pc m) (rrp_next pub w port m)` by metis_tac[rrp_agrees_def,SOME_11] >>
  `?ws. rrp_select pub w port = SOME ws` by metis_tac[rrp_exposes_def,IS_SOME_EXISTS] >>
  unabbrev_all_tac >> simp[rrp_check_def,rrp_row_def] >>
  irule rrp_edges_from_matches >> simp[] >> reverse conj_tac
  >- (fs[rrp_ports_sized_def] >> first_x_assum drule >>
      simp[rr_signature_def,rrp_arms_def]) >>
  rpt strip_tac >>
  qpat_x_assum `!m. OPTREL _ _ _`
    (qspec_then `RRMsg (rr_signature (RRNode name event es)) tag (GENLIST (K 0) a)` mp_tac) >>
  simp[rr_advance_def,rr_reply_def,rrp_next_def,rr_signature_def,rrp_arms_def]
QED

Theorem rrp_cert_iff_agrees:
  rr_valid code /\ rrp_ports_sized pub ==>
  (rrp_cert code pub rel pc w <=> MEM (pc,w) rel /\ rrp_agrees code pub rel)
Proof
  strip_tac >> eq_tac
  >- metis_tac[rrp_cert_sound,rrp_cert_def] >>
  strip_tac >> simp[rrp_cert_def,EVERY_MEM,FORALL_PROD] >>
  rpt strip_tac >>
  `?port. rr_offer code p_1 = SOME port` by metis_tac[rrp_agrees_def] >>
  Cases_on `oEL p_1 code` >> gvs[rr_offer_def] >>
  Cases_on `x` >> irule rrp_agrees_row >> simp[] >>
  `MEM (RRNode n b l) code` by metis_tac[oEL_EQ_EL,MEM_EL] >>
  fs[rr_valid_def,EVERY_MEM] >> metis_tac[rr_node_ok_def]
QED

Theorem rrp_certificate_iff_all_tapes:
  rr_valid c /\ rrp_ports_sized pub ==>
  (rrp_cert c pub rel pc w <=> MEM (pc,w) rel /\
     !tape q v. MEM (q,v) rel ==>
       OPTREL (rrp_results c pub rel)
              (rrj_trace (rr_advance c) q tape)
              (rrp_public_trace pub v (rrp_record c q tape)))
Proof metis_tac[rrp_cert_iff_agrees,rrp_agrees_iff_traces]
QED
