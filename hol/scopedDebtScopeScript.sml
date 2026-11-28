Theory scopedDebtScope
Ancestors scopedDebtAdmission scopedFamilyName witnessHole scopedFamilyEdition scopedFamilyGrowth scopedOperationAllocation commonWitness
          scopedReplyFamily scopedOperationDispatch list rich_list pred_set option pair

(* An unsettled request uses the owner-side image and rule. Each SHA-256
   commitment arrives as four big-endian 64-bit words; the comparison itself
   imposes no algebraic assumptions on how their values were computed. *)
Datatype:
  sds_pin = SDSPin num num num 'a num num (num # num # num) 'b
End
Definition sds_digest_def:
  sds_digest (a:num,b:num,c:num,d:num) = [a;b;c;d]
End
Definition sds_words_def:
  sds_words imageKey ruleKey (SDSPin owner branch epoch image donor publication (root,key,value) rule) =
    [54n;1;owner;branch;epoch;donor;publication;root;key;value] ++
    sds_digest (imageKey image) ++ sds_digest (ruleKey rule)
End

Triviality sds_digest_pairs:
  sds_digest x ++ sds_digest y = sds_digest v ++ sds_digest w <=> x = v /\ y = w
Proof PairCases_on `x` >> PairCases_on `y` >> PairCases_on `v` >> PairCases_on `w` >> simp[sds_digest_def]
QED

Theorem sds_words_exact:
  sds_words ik rk (SDSPin a b e im d r f rule) =
  sds_words ik rk (SDSPin A B E IM D R Fct RULE) <=>
    a = A /\ b = B /\ e = E /\ d = D /\ r = R /\ f = Fct /\
    ik im = ik IM /\ rk rule = rk RULE
Proof
  PairCases_on `f` >> PairCases_on `Fct` >>
  simp[sds_words_def,sds_digest_pairs,GSYM APPEND_ASSOC] >> metis_tac[]
QED

(* On the two objects actually compared, separating commitments suffice
   to infer structural equality. An unrelated collision makes no difference. *)
Theorem sds_object_pin:
  (ik im = ik IM ==> im = IM) /\ (rk rule = rk RULE ==> rule = RULE) ==>
  (sds_words ik rk (SDSPin a b e im d r f rule) =
     sds_words ik rk (SDSPin A B E IM D R Fct RULE) <=>
   SDSPin a b e im d r f rule = SDSPin A B E IM D R Fct RULE)
Proof simp[sds_words_exact] >> metis_tac[]
QED

Theorem sds_moved_scope:
  a <> A \/ b <> B \/ e <> E \/ d <> D \/ r <> R \/ f <> Fct \/
    ik im <> ik IM \/ rk rule <> rk RULE ==>
  common_decision (sds_words ik rk (SDSPin a b e im d r f rule))
                  (sds_words ik rk (SDSPin A B E IM D R Fct RULE)) cases candidate = 1
Proof simp[common_decision_def,sds_words_exact] >> metis_tac[]
QED

(* The owner can lose authority while Candle replays the proof outside the
   write transaction. Given its saved outstanding slot, the owner compares
   the claim again at commit, with the already replayed proof still attached. *)
Theorem sds_checked_at_commit:
  read_guard (sds_words ik rk commitPin,commitCases)
    (return_guard replay pending (sds_words ik rk checkPin,checkCases)
       (ticket,sds_words ik rk donorPin,donorCases) candidate proof) = SOME answer <=>
  pending = (ticket,sds_words ik rk donorPin,donorCases) /\
  sds_words ik rk donorPin = sds_words ik rk checkPin /\
  sds_words ik rk checkPin = sds_words ik rk commitPin /\
  donorCases = checkCases /\ checkCases = commitCases /\
  replay (sds_words ik rk commitPin,commitCases) candidate proof /\
  commitCases <> [] /\ (!label ws. MEM (label,ws) commitCases ==> MEM candidate ws) /\
  answer = candidate
Proof simp[return_then_read] >> metis_tac[]
QED

(* Selection records only positive observations. Replaying an earlier
   parked turn must still recover its original negative observations when
   a sibling proof has paid another ground in the meantime. *)
Definition sds_positive_def:
  sds_positive fs slots = FILTER (λf. MEM f fs) (sf_holes [] slots)
End
Theorem sds_positive_mem:
  MEM fact (sds_positive fs slots) <=> MEM fact (MAP SND slots) /\ MEM fact fs
Proof simp[sds_positive_def,sf_holes_mem,MEM_FILTER] >> metis_tac[]
QED

Triviality sds_filter_on_members:
  !xs. (!x. MEM x xs ==> (P x <=> Q x)) ==> FILTER P xs = FILTER Q xs
Proof Induct >> simp[] >> metis_tac[]
QED
Theorem sds_positive_recovers_holes:
  sf_holes (sds_positive fs slots) slots = sf_holes fs slots
Proof
  simp_tac std_ss [sf_holes_def] >> rpt AP_TERM_TAC >>
  irule sds_filter_on_members >> simp[sds_positive_mem]
QED

Definition sds_recheck_def:
  sds_recheck now historical edition q row journal =
    if EVERY (λg. MEM g now) historical then SOME (sf_gate historical edition q row journal)
    else NONE
End
Theorem sds_replay_parked:
  sf_gate old edition q row journal = SFWait slots debt ==>
  (sds_recheck now (sds_positive old slots) edition q row journal = SOME (SFWait slots debt) <=>
   set (sds_positive old slots) SUBSET set now)
Proof
  Cases_on `edition` >>
  simp[sds_recheck_def,EVERY_MEM,SUBSET_DEF] >> strip_tac >>
  Cases_on `sf_require (row::journal) l` >> gvs[sf_gate_def] >>
  BasicProvers.every_case_tac >> gvs[sds_positive_recovers_holes] >> metis_tac[]
QED

(* The grant machine may change state at each allowed action. Reading a
   recorded turn's positive family footprint leaves that state alone. *)
Datatype:
  sds_evidence = SDSGrant 'a | SDSRead ((num # num # num) list)
End
Definition sds_replay_def:
  sds_replay grant funds state [] = SOME state /\
  sds_replay grant funds state (SDSGrant g::tail) =
    OPTION_BIND (grant state g) (λs. sds_replay grant funds s tail) /\
  sds_replay grant funds state (SDSRead positive::tail) =
    (if EVERY (λf. MEM f funds) positive then sds_replay grant funds state tail else NONE)
End
Theorem sds_prefix:
  !prefix state. sds_replay grant fs state (prefix ++ suffix) =
    OPTION_BIND (sds_replay grant fs state prefix) (λs. sds_replay grant fs s suffix)
Proof
  Induct >> simp[sds_replay_def] >> Cases_on `h` >> simp[sds_replay_def] >>
  rpt gen_tac >- (Cases_on `grant state a` >> simp[]) >> IF_CASES_TAC >> simp[]
QED
Theorem sds_revoked_prefix:
  sds_replay grant fs state prefix = SOME middle /\ grant middle g = NONE ==>
  sds_replay grant fs state (prefix ++ SDSGrant g::suffix) = NONE
Proof simp[sds_prefix,sds_replay_def]
QED
Theorem sds_revoked_fact:
  MEM f positive /\ ~MEM f fs ==>
  sds_replay grant fs state (prefix ++ SDSRead positive::suffix) = NONE
Proof
  simp[sds_prefix,sds_replay_def,EVERY_MEM] >>
  Cases_on `sds_replay grant fs state prefix` >> simp[] >> metis_tac[]
QED

Definition sds_reads_def:
  sds_reads [] = [] /\
  sds_reads (SDSGrant g::tail) = sds_reads tail /\
  sds_reads (SDSRead needed::tail) = needed ++ sds_reads tail
End
Definition sds_grants_def:
  sds_grants [] = [] /\
  sds_grants (SDSGrant g::tail) = SDSGrant g::sds_grants tail /\
  sds_grants (SDSRead positive::tail) = sds_grants tail
End

(* A changed policy can take a completely different path through its own
   states. Only its successful handling of the ordered grant word and the
   reached positive facts determine readmission of this prefix. *)
Theorem sds_prefix_requirements:
  !log state final. sds_replay grant fs state log = SOME final <=>
    sds_replay grant [] state (sds_grants log) = SOME final /\
    set (sds_reads log) SUBSET set fs
Proof
  Induct >> simp[sds_replay_def,sds_reads_def,sds_grants_def] >>
  Cases_on `h` >> rpt gen_tac >> simp[sds_replay_def,sds_reads_def,sds_grants_def]
  >- (Cases_on `grant state a` >> simp[]) >>
  simp[SUBSET_DEF,EVERY_MEM] >> metis_tac[]
QED

(* A successful donor replay and a fully funded family can coexist with a
   disabled live return. The active call, its ancestors and the return
   route have their own receiving permissions at the current cut. *)
Theorem sds_revoked_live_grant:
  ~cut.allowed F caller (sod_site binding) binding \/
  ~cut.allowed T (sod_site binding) caller binding \/
  (?src b. MEM (src,b) stack /\ ~cut.allowed F src (sod_site b) b) ==>
  !funds ed slots. ~sfd_release funds ed cut publication stack caller binding slot arg answer nested row back slots
Proof
  strip_tac >> rpt gen_tac >> Cases_on `ed` >>
  simp[sfd_release_def,sod_home_def,sod_suspended_def,EVERY_MEM,FORALL_PROD,EXISTS_PROD] >> Cases_on `src` >> metis_tac[]
QED

Theorem sds_unbound_while_waiting:
  soa_wf s /\ s.serving site opid = SOME h /\ sod_bound h = SODBinding opid site e /\
  RTC soa_step (soa_unbind s site opid) t ==>
  !funds ed slots. ~sfd_release funds ed (soa_cut t ambient) publication stack caller (sod_bound h)
      slot arg ans nested row back slots /\
    ~sfd_release funds ed arrival (soa_cut t ambient) stack caller (sod_bound h)
      slot arg ans nested row back slots
Proof
  strip_tac >> `soa_retired t site opid e` by metis_tac[soa_epoch_retired,soa_retired_forever] >>
  rpt gen_tac >> Cases_on `ed` >>
  gvs[soa_retired_def,sfd_release_def,sod_home_def,sod_live_def,soa_cut_def,sod_site_def,sod_name_def] >>
  metis_tac[]
QED

Theorem sds_deposits_release:
  sf_gate initial (SFEdition ty ver cs) (sod_question caller slot b arg) row children =
      SFWait slots missing ==>
  ((?funded. sdp_run check scope rules slots initial offers = SOME funded /\
     sfd_release funded (SFEdition ty ver cs) arrival pub stack caller b slot arg ans children row back slots) <=>
   ALL_DISTINCT (MAP FST offers) /\ set (MAP FST offers) = set missing /\
   EVERY (λ(g,c). sdp_authorized check scope rules slots g c) offers /\
   SND (sod_signature (sod_name b)) = ty /\
   sod_home sod_event admit_row arrival pub stack caller b ans
      (sod_question caller slot b arg) children row back)
Proof simp[sfd_release_exact] >> metis_tac[sdp_release_iff]
QED

(* The return sends only the new nested rows in its ordinary packet, then
   appends the complete family archive. The archive records the entire
   reached journal (inherited rows followed by nested rows) and tagged slots. *)
Definition sds_archive_def:
  sds_archive ed row journal slots =
    let code = sfn_result_words (SFNFamily ed) in
    [1;LENGTH code] ++ code ++ row ++ [LENGTH journal] ++ FLAT journal ++
    [LENGTH slots] ++ FLAT (MAP (λ(id,r,k,v). [id;r;k;v]) slots)
End
Definition sds_return_wire_def:
  sds_return_wire (SFEdition ty ver cs) arrival pub stack caller b slot arg ans
       prior nested row slots (SODTransit sender receiver path cursor words) <=>
    let bare = sod_packet row nested;
        proof = sds_archive (SFEdition ty ver cs) row (prior ++ nested) slots in
    words = bare ++ LENGTH proof::proof /\ SND (sod_signature (sod_name b)) = ty /\
    sod_home sod_event admit_row arrival pub stack caller b ans (sod_question caller slot b arg)
      nested row (SODTransit sender receiver path cursor bare)
End

Theorem sds_wire_after_donations:
  sf_gate initial edition (sod_question caller slot b arg) row (prior ++ nested) = SFWait slots missing ==>
  ((?funded. sdp_run check scope rules slots initial offers = SOME funded /\
      sf_gate funded edition (sod_question caller slot b arg) row (prior ++ nested) = SFPaid slots /\
      sds_return_wire edition arrival pub stack caller b slot arg ans prior nested row slots back) <=>
   ALL_DISTINCT (MAP FST offers) /\ set (MAP FST offers) = set missing /\
   EVERY (λ(g,c). sdp_authorized check scope rules slots g c) offers /\
   sds_return_wire edition arrival pub stack caller b slot arg ans prior nested row slots back)
Proof metis_tac[sdp_release_iff]
QED

Theorem sds_wire_route:
  sds_return_wire edition arrival pub stack caller b slot arg ans prior nested row slots
    (SODTransit src dst path cursor words) ==>
  src = sod_site b /\ dst = caller /\ arrival.channels T src dst = SOME path /\
  arrival.permitted path /\ (case arrival.prior path of NONE => T | SOME n => n < cursor) /\
  words = sod_packet row nested ++
     LENGTH (sds_archive edition row (prior ++ nested) slots)::sds_archive edition row (prior ++ nested) slots
Proof Cases_on `edition` >> simp[sds_return_wire_def,sod_home_def,sod_routed_exact]
QED

(* Policy action IDs are those of runtime/scoped_policy.py. The augmented
   declaration carries the selected edition, and its handler retains the
   original provider and generation. Each of the three directed grants
   sees the state left by its predecessor. *)
Definition sds_edition_requests_def:
  sds_edition_requests caller issuer serial ty site epoch old chosen =
    if old = chosen then [] else
    let opid = SFNOp issuer serial ty (SFNFamily chosen);
        handler = SFNHandler opid site epoch in
    [SDSGrant (6n,issuer,site,opid,handler);
     SDSGrant (3n,caller,site,opid,handler);
     SDSGrant (4n,site,caller,opid,handler)]
End

Theorem sds_edition_at_prefix:
  sds_replay grant funds initial prefix = SOME here ==>
  let opid = SFNOp issuer serial ty (SFNFamily chosen);
      handler = SFNHandler opid site epoch in
  (sds_replay grant funds initial
     (prefix ++ sds_edition_requests caller issuer serial ty site epoch old chosen) = SOME final <=>
   if old = chosen then final = here else
     ?one two. grant here (6,issuer,site,opid,handler) = SOME one /\
               grant one (3,caller,site,opid,handler) = SOME two /\
               grant two (4,site,caller,opid,handler) = SOME final)
Proof
  strip_tac >> simp[LET_THM,sds_prefix,sds_edition_requests_def] >>
  IF_CASES_TAC >> simp[sds_replay_def,OPTION_BIND_SOME] >> metis_tac[]
QED
