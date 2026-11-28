Theory interactionFieldDialogue
Ancestors replyAdaptive replyProtocolObservation replyProtocolExposure replyProtocolCut
          replyProtocol dependentFrameDemand requestTransport residentCalculus list option pred_set pair

(* A field dialogue's saved image consists of its authored code, the static
   context, its lexical values and its previously accepted field prefix. A
   query evaluates the address at that prefix and reopens its proof at fs. *)
Definition ifd_ask_def:
  ifd_ask G env p past fs =
    rpo_screen (REVERSE past ++ env) (rp_inspect G env p past fs)
End

Datatype:
  ifd_reply = IFDInvalid | IFDFinished | IFDMissing ((num # num # num) list)
            | IFDAccepted (num list)
End

Definition ifd_field_debt_def[simp]:
  ifd_field_debt NONE (x:num) = ([]:(num#num#num) list) /\
  ifd_field_debt (SOME (r,k)) x = [(r,k,x)]
End

(* Blocked observation returns the prior obligations. At an already open
   field a failed send returns exactly the candidate's membership triple.
   Acceptance retains the input even if its new continuation has holes. *)
Definition ifd_send_def:
  ifd_send G env p past fs x =
    case ifd_ask G env p past fs of
      RPOInvalid => IFDInvalid | RPONeeds holes => IFDMissing holes
    | RPOOpen (RPOResult a v) => IFDFinished
    | RPOOpen (RPOField a) =>
      if rpa_admits fs a x then IFDAccepted (past ++ [x])
      else IFDMissing (ifd_field_debt a x)
End

Theorem ifd_ask_pin:
  ifd_ask G env p (past ++ more) fs = rpa_pin G env p past (more,fs)
Proof simp[ifd_ask_def,rpa_pin_def,rpo_adequate]
QED

Theorem ifd_send_open:
  ifd_send G env p past fs x = IFDAccepted out <=>
    out = past ++ [x] /\
    ?addr. ifd_ask G env p past fs = RPOOpen (RPOField addr) /\ rpa_admits fs addr x
Proof
  Cases_on `ifd_ask G env p past fs` >> simp[ifd_send_def] >>
  Cases_on `r` >> simp[] >> rw[] >> metis_tac[]
QED

Theorem ifd_send_next:
  IS_SOME (rpa_next (more,fs) (rpa_pin G env p past (more,fs)) (RPASend x)) <=>
  ifd_send G env p (past ++ more) fs x = IFDAccepted ((past ++ more) ++ [x])
Proof
  simp[ifd_send_open,ifd_ask_pin] >>
  Cases_on `rpa_pin G env p past (more,fs)` >> simp[rpa_next_def] >>
  Cases_on `r` >> simp[] >> rw[]
QED

Theorem ifd_wait_source:
  ifd_ask G env p past fs = RPOOpen (RPOField addr) <=>
  ?A. rp_inspect G env p past fs = RPWait A /\ addr = rpo_address (REVERSE past ++ env) A
Proof
  Cases_on `rp_inspect G env p past fs` >> simp[ifd_ask_def] >> metis_tac[]
QED

Triviality ifd_received_env:
  rp_receive (rc_admits fs) (p,env) past = SOME(q,ws) ==> ws = REVERSE past ++ env
Proof
  simp[rp_receive_exact] >> Cases_on `rp_walk (p,env) past` >> simp[] >>
  PairCases_on `x` >> simp[] >> rw[] >> gvs[] >> metis_tac[rpo_walk_environment]
QED

Theorem ifd_send_source:
  ifd_send G env p past fs x = IFDAccepted out <=>
    out = past ++ [x] /\ rp_check_code G p /\
    ?q ws A tail. rp_receive (rc_admits fs) (p,env) past = SOME(q,ws) /\
       rp_live (rc_admits fs) q ws = SOME (RPField A tail) /\
       rp_take (rc_admits fs) (q,ws) x = SOME(tail,x::ws)
Proof
  simp[ifd_send_open,ifd_wait_source,rp_wait_exact,rp_take_def,AllCaseEqs()] >>
  eq_tac >> rw[] >> gvs[] >> imp_res_tac ifd_received_env >> gvs[] >>
  metis_tac[rpa_field_typed]
QED

(* One offer can have two debts: reopening the historical path and paying
   for the newly proposed value. Compute their union before a donation so
   that one request can justify both. NONE means no donation can do so. *)
Definition ifd_bill_def:
  ifd_bill G env p past fs x =
    case rpo_describe G env p past of
      SOME (RPOField addr,ds) => SOME (df_missing fs (ds ++ ifd_field_debt addr x))
    | _ => NONE
End

Theorem ifd_debt_covered:
  rpa_admits fs addr x <=> set (ifd_field_debt addr x) SUBSET set fs
Proof Cases_on `addr` >> simp[] >> PairCases_on `x'` >> simp[]
QED

Theorem ifd_recut_fiber:
  rpo_describe G env p past = SOME(RPOField addr,ds) ==>
  (ifd_send G env p past fs x = IFDAccepted out <=>
   out = past ++ [x] /\ set ds SUBSET set fs /\ rpa_admits fs addr x)
Proof
  strip_tac >> simp[ifd_send_open,ifd_ask_def,GSYM rpo_adequate,rpo_at_def,LET_THM] >>
  rw[] >> fs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Theorem ifd_bill_least:
  ifd_send G env p past (gift ++ fs) x = IFDAccepted out <=>
  out = past ++ [x] /\ ?need. ifd_bill G env p past fs x = SOME need /\ set need SUBSET set gift
Proof
  Cases_on `rpo_describe G env p past`
  >- simp[ifd_send_open,ifd_bill_def,ifd_ask_def,GSYM rpo_adequate,rpo_at_def] >>
  PairCases_on `x'` >> Cases_on `x'0`
  >- (drule (GEN_ALL ifd_recut_fiber) >> strip_tac >>
      simp[ifd_bill_def,GSYM df_missing_least,df_missing_empty,ifd_debt_covered]) >>
  simp[ifd_bill_def,ifd_send_open,ifd_ask_def,GSYM rpo_adequate,rpo_at_def,LET_THM] >> rw[]
QED

(* Predicates on a live offer quantify over its current admitted values.
   At a growing fact table, obligations are exactly the newly admitted
   members of this one evaluated address. An unrestricted field ranges
   over every natural already at the old cut. *)
Definition ifd_all_def:
  ifd_all G env p past fs P <=>
    !x. ifd_send G env p past fs x = IFDAccepted (past ++ [x]) ==> P x
End

Theorem ifd_ground_obligations:
  rpo_describe G env p past = SOME (RPOField (SOME (r,k)),ds) /\ set ds SUBSET set fs ==>
  (ifd_all G env p past (gift ++ fs) P <=>
   ifd_all G env p past fs P /\ !x. MEM (r,k,x) gift /\ ~MEM (r,k,x) fs ==> P x)
Proof
  strip_tac >> drule (GEN_ALL ifd_recut_fiber) >> strip_tac >>
  `set ds SUBSET set (gift ++ fs)` by (fs[SUBSET_DEF] >> metis_tac[]) >>
  simp[ifd_all_def] >> metis_tac[]
QED

(* Across all future cuts a custodian may supply any finite donation from
   a particular authorization domain D. A single permitted triple suffices
   to distinguish every additional pointwise obligation. *)
Theorem ifd_authorized_futures:
  rpo_describe G env p past = SOME (RPOField (SOME (r,k)),ds) /\ set ds SUBSET set fs ==>
  ((!gift. set gift SUBSET D ==> ifd_all G env p past (gift ++ fs) P) <=>
    ifd_all G env p past fs P /\ !x. (r,k,x) IN D /\ ~MEM (r,k,x) fs ==> P x)
Proof
  strip_tac >>
  `!gift. ifd_all G env p past (gift ++ fs) P <=>
    ifd_all G env p past fs P /\ !x. MEM (r,k,x) gift /\ ~MEM (r,k,x) fs ==> P x`
    by metis_tac[ifd_ground_obligations] >>
  simp[] >> eq_tac >> strip_tac
  >- (conj_tac >- (first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
      rpt strip_tac >> first_x_assum (qspec_then `[(r,k,x)]` mp_tac) >> simp[]) >>
  rw[] >> fs[SUBSET_DEF] >> metis_tac[]
QED

(* A dependent section returns evidence, whose new acceptance condition
   may vary with the selected value. Its computation can fail on a retained
   witness as well as leave a new case unfilled. Values outside the target
   fiber are never consulted. *)
Definition ifd_section_def:
  ifd_section addr fs Q section <=>
    !x. rpa_admits fs addr x ==> ?y. section x = SOME y /\ Q x y
End

Definition ifd_graft_def:
  ifd_graft addr old fresh held move fill x =
    if ~rpa_admits fresh addr x then NONE else
    if rpa_admits old addr x then OPTION_BIND (held x) (move x) else fill x
End

Theorem ifd_graft_exact:
  ifd_section addr fresh Q (ifd_graft addr old fresh held move fill) <=>
   (!x. rpa_admits old addr x /\ rpa_admits fresh addr x ==>
          ?y z. held x = SOME y /\ move x y = SOME z /\ Q x z) /\
   (!x. ~rpa_admits old addr x /\ rpa_admits fresh addr x ==>
          ?z. fill x = SOME z /\ Q x z)
Proof
  simp[ifd_section_def,ifd_graft_def,AllCaseEqs(),SF CONJ_ss] >>
  eq_tac >> rpt strip_tac >> res_tac >> fs[] >> metis_tac[]
QED

(* If the middle fiber retains earlier members, two revalidations compose.
   A case opened at the middle cut must run its middle filler then its
   second transport. Only a case first opened at the final cut runs the
   second filler. The final cut may revoke any subset. *)
Theorem ifd_graft_compose:
  (!x. rpa_admits old addr x ==> rpa_admits mid addr x) ==>
  ifd_graft addr mid fresh (ifd_graft addr old mid held h fill) k later =
  ifd_graft addr old fresh held (λx y. OPTION_BIND (h x y) (k x))
    (λx. if rpa_admits mid addr x then OPTION_BIND (fill x) (k x) else later x)
Proof
  strip_tac >> simp[FUN_EQ_THM,ifd_graft_def] >> gen_tac >>
  Cases_on `rpa_admits fresh addr x` >> Cases_on `rpa_admits mid addr x` >>
  Cases_on `rpa_admits old addr x` >> fs[] >> TRY (metis_tac[]) >>
  Cases_on `held x` >> simp[]
QED

Theorem ifd_graft_ground:
  rpo_describe G env p past = SOME(RPOField addr,ds) /\ set ds SUBSET set fs ==>
  (ifd_all G env p past fs (λx. ?z. section x = SOME z /\ Q x z) <=>
   ifd_section addr fs Q section)
Proof
  strip_tac >> drule (GEN_ALL ifd_recut_fiber) >> strip_tac >>
  simp[ifd_all_def,ifd_section_def]
QED

(* A filler or a transport itself can be an arbitrary resident field
   program, with its own saved prefix of subsidiary replies. Compare the
   computed address in that program's lexical context to the required one.
   This also works when two different index terms name the same address. *)
Definition ifd_witness_def:
  ifd_witness G env p answers fs addr =
    case ifd_ask G env p answers fs of
      RPOOpen (RPOResult actual z) =>
        if addr = actual /\ rpa_admits fs addr z then SOME z else NONE
    | _ => NONE
End

Theorem ifd_witness_exact:
  ifd_witness G env p answers fs addr = SOME z <=>
  ifd_ask G env p answers fs = RPOOpen (RPOResult addr z) /\ rpa_admits fs addr z
Proof
  Cases_on `ifd_ask G env p answers fs` >> simp[ifd_witness_def] >>
  Cases_on `r` >> simp[] >> rw[] >> metis_tac[]
QED

(* A well-typed initial environment buys the final membership check from
   source soundness. Empty or unfinished reply images do not mint a value. *)
Theorem ifd_witness_typed:
  rc_sem_env (rc_admits fs) G (rq_env env) ==>
  (ifd_witness G env p answers fs addr = SOME z <=>
    ?A. rp_inspect G env p answers fs = RPYield A z /\
        addr = rpo_address (REVERSE answers ++ env) A)
Proof
  strip_tac >> simp[ifd_witness_exact,ifd_ask_def] >>
  Cases_on `rp_inspect G env p answers fs` >> simp[] >>
  eq_tac >> strip_tac >> gvs[] >> metis_tac[rp_yield_typed,rpa_field_typed]
QED

(* Programs choose a saved answer prefix using the offered value x and,
   for old members, their held witness y. Their code is interpreted under
   those lexical parameters at the receiving cut. *)
Definition ifd_program_graft_def:
  ifd_program_graft addr old fresh held G env B mover moved filler filled =
    ifd_graft addr old fresh held
      (λx y. ifd_witness (RNat::RNat::G) (y::x::env) mover (moved x y) fresh
                          (rpo_address (x::env) B))
      (λx. ifd_witness (RNat::G) (x::env) filler (filled x) fresh
                        (rpo_address (x::env) B))
End

Theorem ifd_program_section:
  ifd_section addr fresh (λx z. rc_sem_type (rc_admits fresh) (rq_env (x::env)) B z)
    (ifd_program_graft addr old fresh held G env B mover moved filler filled) <=>
  (!x. rpa_admits old addr x /\ rpa_admits fresh addr x ==>
      ?y z. held x = SOME y /\
            ifd_witness (RNat::RNat::G) (y::x::env) mover (moved x y) fresh
                        (rpo_address (x::env) B) = SOME z) /\
  (!x. ~rpa_admits old addr x /\ rpa_admits fresh addr x ==>
      ?z. ifd_witness (RNat::G) (x::env) filler (filled x) fresh
                      (rpo_address (x::env) B) = SOME z)
Proof
  simp[ifd_program_graft_def,ifd_graft_exact,ifd_witness_exact,rpa_field_typed,GSYM CONJ_ASSOC]
QED
