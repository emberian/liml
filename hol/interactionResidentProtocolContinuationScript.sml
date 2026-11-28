Theory interactionResidentProtocolContinuation
Ancestors interactionResidentProtocol interactionResidentSourceJournal
          interactionResident option list pair

(* A checked list can be brought along a run. The archived witness itself
   stays byte-for-byte identical. Only the address and the public world move. *)
Theorem rrp_cert_member:
  rrp_cert c pub rel pc w /\ MEM (q,v) rel ==> rrp_cert c pub rel q v
Proof simp[rrp_cert_def]
QED

Theorem rrp_cert_after_tape:
  rrp_cert c pub rel pc w /\ rrj_trace (rr_advance c) pc tape = SOME(q,rows) ==>
  ?v publicRows. rrp_public_trace pub w (rrp_record c pc tape) = SOME(v,publicRows) /\
    rrp_cert c pub rel q v /\ (?port. rr_offer c q = SOME port /\ rrp_exposes pub v port) /\
    LIST_REL (rrp_rows c pub rel) rows publicRows
Proof
  strip_tac >>
  `rrp_agrees c pub rel /\ MEM (pc,w) rel` by metis_tac[rrp_cert_sound,rrp_cert_def] >>
  drule_all rrp_agrees_trace >> disch_then (qspec_then `tape` mp_tac) >>
  Cases_on `rrp_public_trace pub w (rrp_record c pc tape)` >> simp[] >>
  PairCases_on `x` >> simp[rrp_results_def] >> metis_tac[rrp_cert_member]
QED

(* A refusal can also be followed by a retry. Neither register changes
   on that first turn, even if the message matches another permitted offer. *)
Theorem rrp_cert_after_refusal:
  rrp_cert c pub rel pc w /\ rr_offer c pc = SOME port /\ rr_advance c pc m = NONE ==>
  rrp_next pub w port m = NONE /\
  !next. OPTREL (λq v. rrp_cert c pub rel q v)
    (rr_advance c pc next) (rrp_next pub w port next)
Proof
  strip_tac >>
  `!msg. OPTREL (λq v. MEM (q,v) rel) (rr_advance c pc msg) (rrp_next pub w port msg)`
    by metis_tac[rrp_cert_sound,rrp_cert_def,rrp_agrees_def,SOME_11] >>
  conj_tac
  >- (first_x_assum (qspec_then `m` mp_tac) >> Cases_on `rrp_next pub w port m` >> simp[]) >>
  gen_tac >> first_x_assum (qspec_then `next` mp_tac) >>
  Cases_on `rr_advance c pc next` >> Cases_on `rrp_next pub w port next` >> simp[] >>
  metis_tac[rrp_cert_member]
QED
