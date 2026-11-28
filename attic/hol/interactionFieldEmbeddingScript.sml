Theory interactionFieldEmbedding
Ancestors interactionResident interactionResidentLaws interactionResidentMount list rich_list alist option pair arithmetic

(* A control class has a labelled, ordered public schema and one successor
   class for each branch tag. Fields may still alter private semantic state. *)
Definition ife_schema_def:
  ife_schema (RRPort name event schema) = schema
End

Definition ife_tag_def:
  ife_tag (RRMsg expect tag fields) = tag
End

Definition ife_edges_def:
  ife_edges jump schema = MAP (λ(k,a). (k,a,jump k)) schema
End

Definition ife_row_def:
  ife_row (RRPort name event schema) jump = RRNode name event (ife_edges jump schema)
End

Definition ife_code_def:
  ife_code bound ports jump = GENLIST (λi. ife_row (ports i) (jump i)) bound
End

Definition ife_ports_profile_def:
  ife_ports_profile bound ports jump <=>
    0 < bound /\ !i. i < bound ==>
      ALL_DISTINCT (MAP FST (ife_schema (ports i))) /\
      !tag arity. MEM (tag,arity) (ife_schema (ports i)) ==> jump i tag < bound
End

Definition ife_factors_def:
  ife_factors get adv good pack bound ports jump <=>
    !s. good s ==> pack s < bound /\ get s = SOME (ports (pack s)) /\
      !m. (IS_SOME (adv s m) <=> rr_accepts (ports (pack s)) m) /\
          !t. adv s m = SOME t ==> good t /\ pack t = jump (pack s) (ife_tag m)
End

Triviality ife_schema_edges:
  !schema. MAP (λ(k,a,p). (k,a)) (ife_edges jump schema) = schema
Proof
  Induct >> simp[ife_edges_def] >> gen_tac >> PairCases_on `h` >> fs[ife_edges_def]
QED

Triviality ife_edge_lookup:
  !schema. ALOOKUP (ife_edges jump schema) tag =
    OPTION_MAP (λarity. (arity,jump tag)) (ALOOKUP schema tag)
Proof
  Induct >> simp[ife_edges_def] >> gen_tac >> PairCases_on `h` >>
  fs[ife_edges_def] >> rw[]
QED

Theorem ife_signature[simp]:
  rr_signature (ife_row port jump) = port
Proof
  Cases_on `port` >> simp[ife_row_def,rr_signature_def,ife_schema_edges]
QED

Theorem ife_reply:
  rr_reply (ife_row port jump) m =
    if rr_accepts port m then SOME (jump (ife_tag m)) else NONE
Proof
  Cases_on `port` >> Cases_on `m` >>
  simp[rr_reply_def,ife_row_def,rr_signature_def,ife_schema_edges,rr_accepts_def,ife_tag_def,
       ife_edge_lookup] >>
  Cases_on `ALOOKUP l n'` >> simp[] >> rw[]
QED

Theorem ife_node:
  rr_node_ok bound (ife_row port jump) <=>
    ALL_DISTINCT (MAP FST (ife_schema port)) /\
    !tag arity. MEM (tag,arity) (ife_schema port) ==> jump tag < bound
Proof
  Cases_on `port` >>
  simp[ife_row_def,rr_node_ok_def,ife_schema_def,ife_edges_def,EVERY_MEM,MEM_MAP,
       PULL_EXISTS,EXISTS_PROD,FORALL_PROD,MAP_MAP_o,combinTheory.o_DEF,LAMBDA_PROD] >>
  `MAP (λ(a:num,b:num). a) l = MAP FST l` by
    (irule MAP_CONG >> simp[FORALL_PROD]) >> simp[] >> metis_tac[]
QED

Theorem ife_valid_exact:
  rr_valid (ife_code n ports jump) <=> ife_ports_profile n ports jump
Proof
  simp[rr_valid_def,ife_code_def,ife_ports_profile_def,EVERY_EL,ife_node] >>
  Cases_on `n` >> simp[GENLIST_CONS]
QED

Theorem ife_at:
  i < n ==>
  rr_offer (ife_code n ports jump) i = SOME (ports i) /\
  !m. rr_advance (ife_code n ports jump) i m =
       if rr_accepts (ports i) m then SOME (jump i (ife_tag m)) else NONE
Proof
  simp[rr_offer_def,rr_advance_def,ife_code_def,oEL_THM,ife_reply]
QED

Triviality ife_option:
  (((if enabled then SOME target else NONE) = OPTION_MAP pack answer) /\
   (!t. answer = SOME t ==> good t)) <=>
  ((IS_SOME answer <=> enabled) /\ (!t. answer = SOME t ==> good t /\ pack t = target))
Proof
  Cases_on `answer` >> Cases_on `enabled` >> simp[] >> metis_tac[]
QED

Theorem ife_length[simp]:
  LENGTH (ife_code n ports jump) = n
Proof
  simp[ife_code_def]
QED

Theorem ife_factors_exact:
  irm_implements get adv good pack (ife_code n ports jump) <=>
  ife_factors get adv good pack n ports jump
Proof
  pure_rewrite_tac[irm_implements_def,ife_factors_def,ife_length] >>
  eq_tac >> strip_tac >> gen_tac >> disch_tac >> first_x_assum drule >>
  Cases_on `pack s < n` >> simp[] >>
  qspecl_then [`pack s`,`n`,`ports`,`jump`] mp_tac (Q.GENL [`i`,`n`,`ports`,`jump`] ife_at) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >> simp[ife_option] >> metis_tac[ife_option]
QED
Definition ife_dest_def:
  ife_dest (RRNode name event edges) tag = SND (rr_branch edges tag)
End

Definition ife_ports_at_def:
  ife_ports_at code i = rr_signature (EL i code)
End

Definition ife_next_at_def:
  ife_next_at code i = ife_dest (EL i code)
End

Theorem ife_read_row:
  rr_node_ok n row ==> ife_row (rr_signature row) (ife_dest row) = row
Proof
  Cases_on `row` >>
  simp[rr_node_ok_def,rr_signature_def,ife_row_def,ife_edges_def,LIST_EQ_REWRITE] >>
  rpt strip_tac >>
  rename1 `i < LENGTH edges` >>
  drule_all ALOOKUP_ALL_DISTINCT_EL >>
  Cases_on `EL i edges` >> Cases_on `r` >> simp[ife_dest_def,rr_branch_def,EL_MAP]
QED

Theorem ife_read_code:
  rr_valid code ==> ife_code (LENGTH code) (ife_ports_at code) (ife_next_at code) = code
Proof
  strip_tac >> once_rewrite_tac[LIST_EQ_REWRITE] >> simp[ife_code_def] >>
  rpt strip_tac >> simp[ife_ports_at_def,ife_next_at_def] >>
  irule ife_read_row >> qexists_tac `LENGTH code` >> fs[rr_valid_def,EVERY_EL]
QED

(* A necessary and sufficient criterion, including rejection on malformed
   messages. The coding does not demand equality of private semantic states. *)
Theorem ife_classifies:
  (?code. rr_valid code /\ irm_implements get adv good pack code) <=>
  ?n ports jump. ife_ports_profile n ports jump /\ ife_factors get adv good pack n ports jump
Proof
  eq_tac >> strip_tac
  >- (qexistsl_tac [`LENGTH code`,`ife_ports_at code`,`ife_next_at code`] >>
      metis_tac[ife_read_code,ife_valid_exact,ife_factors_exact]) >>
  qexists_tac `ife_code n ports jump` >> metis_tac[ife_valid_exact,ife_factors_exact]
QED

Theorem ife_all_experiments:
  ife_factors get adv good pack n ports jump /\ good s ==>
  let code = ife_code n ports jump;
      src = irm_drive get adv s past selectors;
      exe = irm_drive (rr_offer code) (rr_advance code) (pack s) past selectors in
    FST src = FST exe /\ good (SND src) /\ SND exe = pack (SND src)
Proof
  simp[] >> metis_tac[ife_factors_exact,SIMP_RULE (srw_ss()) [] irm_implements_experiments]
QED

(* An effective presentation supplies one live representative of every class.
   Compilation then needs a finite observation of each representative and one
   well-shaped reply per declared tag. Numeric payloads are unbounded. *)
Definition ife_basis_def:
  ife_basis get adv good pack n rep <=>
    0 < n /\
    (!i. i < n ==> good (rep i) /\ pack (rep i) = i) /\
    (!s. good s ==> pack s < n /\ ?port. get s = SOME port /\
       get (rep (pack s)) = SOME port /\ ALL_DISTINCT (MAP FST (ife_schema port)) /\
       !m. (IS_SOME (adv s m) <=> rr_accepts port m)) /\
    (!s m t. good s /\ adv s m = SOME t ==> good t) /\
    (!s u m k t v. good s /\ good u /\ pack s = pack u /\
       ife_tag m = ife_tag k /\ adv s m = SOME t /\ adv u k = SOME v ==> pack t = pack v)
End

Definition ife_ports_def:
  ife_ports get rep i = case get (rep i) of NONE => RRPort 0 F [] | SOME port => port
End

Definition ife_sample_def:
  ife_sample port tag = RRMsg port tag
    (REPLICATE (case ALOOKUP (ife_schema port) tag of NONE => 0 | SOME arity => arity) 0)
End

Definition ife_sampled_def:
  ife_sampled get adv pack rep i tag =
    case adv (rep i) (ife_sample (ife_ports get rep i) tag) of NONE => 0 | SOME t => pack t
End

Definition ife_learn_def:
  ife_learn get adv pack n rep = ife_code n (ife_ports get rep) (ife_sampled get adv pack rep)
End

Triviality ife_observed:
  ife_basis get adv good pack n rep /\ good s ==>
    pack s < n /\ get s = SOME (ife_ports get rep (pack s)) /\
    ALL_DISTINCT (MAP FST (ife_schema (ife_ports get rep (pack s)))) /\
    !m. (IS_SOME (adv s m) <=> rr_accepts (ife_ports get rep (pack s)) m)
Proof
  rw[ife_basis_def] >> qpat_x_assum `!s. good s ==> pack s < n /\ _` drule >>
  strip_tac >> gvs[ife_ports_def]
QED

Triviality ife_accepted_tag:
  rr_accepts port m ==> IS_SOME (ALOOKUP (ife_schema port) (ife_tag m))
Proof
  Cases_on `port` >> Cases_on `m` >> simp[rr_accepts_def,ife_schema_def,ife_tag_def]
QED

Theorem ife_sample_admits:
  IS_SOME (ALOOKUP (ife_schema port) k) ==> rr_accepts port (ife_sample port k)
Proof
  Cases_on `port` >> simp[ife_schema_def,rr_accepts_def,ife_sample_def] >>
  Cases_on `ALOOKUP l k` >> simp[rr_accepts_def]
QED

Theorem ife_sample_tag[simp]:
  ife_tag (ife_sample port k) = k
Proof
  simp[ife_tag_def,ife_sample_def]
QED

Theorem ife_observed_sample:
  ife_basis get adv good pack n rep /\ i < n /\ IS_SOME (ALOOKUP (ife_schema (ife_ports get rep i)) k) ==>
  ?t. adv (rep i) (ife_sample (ife_ports get rep i) k) = SOME t /\
      good t /\ ife_sampled get adv pack rep i k = pack t /\ pack t < n
Proof
  strip_tac >> `good (rep i) /\ pack (rep i) = i` by fs[ife_basis_def] >>
  `IS_SOME (adv (rep i) (ife_sample (ife_ports get rep i) k))`
    by metis_tac[ife_observed,ife_sample_admits] >>
  Cases_on `adv (rep i) (ife_sample (ife_ports get rep i) k)` >> gvs[ife_sampled_def] >>
  metis_tac[ife_basis_def,ife_observed]
QED

Theorem ife_learned_profile:
  ife_basis get adv good pack n rep ==>
    ife_ports_profile n (ife_ports get rep) (ife_sampled get adv pack rep)
Proof
  strip_tac >> simp[ife_ports_profile_def] >> conj_tac >- fs[ife_basis_def] >>
  rpt strip_tac
  >- (`good (rep i) /\ pack (rep i) = i` by fs[ife_basis_def] >>
      metis_tac[ife_observed]) >>
  `good (rep i) /\ pack (rep i) = i` by fs[ife_basis_def] >>
  `ALL_DISTINCT (MAP FST (ife_schema (ife_ports get rep i)))` by metis_tac[ife_observed] >>
  `ALOOKUP (ife_schema (ife_ports get rep i)) tag = SOME arity`
    by metis_tac[ALOOKUP_ALL_DISTINCT_MEM] >>
  metis_tac[ife_observed_sample,IS_SOME_EXISTS]
QED

Theorem ife_learned_factors:
  ife_basis get adv good pack n rep ==>
    ife_factors get adv good pack n (ife_ports get rep) (ife_sampled get adv pack rep)
Proof
  strip_tac >> simp[ife_factors_def] >> gen_tac >> strip_tac >>
  drule_all ife_observed >> strip_tac >> simp[] >> rpt strip_tac
  >- (fs[ife_basis_def] >> qpat_x_assum `!s m t. good s /\ _ ==> good t` (qspecl_then [`s`,`m`,`t`] mp_tac) >> simp[]) >>
  `rr_accepts (ife_ports get rep (pack s)) m` by (first_x_assum (qspec_then `m` mp_tac) >> simp[]) >>
  drule ife_accepted_tag >> strip_tac >> drule_all ife_observed_sample >> strip_tac >>
  `good (rep (pack s)) /\ pack (rep (pack s)) = pack s` by fs[ife_basis_def] >>
  fs[ife_basis_def] >> qpat_x_assum `!s u m k t v. _ ==> pack t = pack v` (qspecl_then [`s`,`rep (pack s)`,`m`,`ife_sample (ife_ports get rep (pack s)) (ife_tag m)`,`t`,`t'`] mp_tac) >> simp[]
QED

Theorem ife_synthesize:
  ife_basis get adv good pack n rep ==>
    rr_valid (ife_learn get adv pack n rep) /\
    irm_implements get adv good pack (ife_learn get adv pack n rep)
Proof
  simp[ife_learn_def,ife_valid_exact,ife_factors_exact] >>
  metis_tac[ife_learned_profile,ife_learned_factors]
QED

Theorem ife_synthesize_experiments:
  ife_basis get adv good pack n rep /\ good s ==>
  let code = ife_learn get adv pack n rep;
      src = irm_drive get adv s past selectors;
      exe = irm_drive (rr_offer code) (rr_advance code) (pack s) past selectors in
    FST src = FST exe /\ good (SND src) /\ SND exe = pack (SND src)
Proof
  simp[ife_learn_def] >> metis_tac[ife_learned_factors,SIMP_RULE (srw_ss()) [] ife_all_experiments]
QED
