Theory interactionResidentReplay
Ancestors interactionResident interactionNet alist list option pair arithmetic pred_set

(* Each recorded row identifies the concrete offer acknowledged at this
   step and the tag actually sent. The permission may depend on the reached
   control and the complete offered type, selected tag and payload. A failed row leaves its source
   control available for inspection and retry. *)
Datatype:
  rrt_fault = RRTImage | RRTOffer | RRTPermission | RRTTransition
End

Datatype:
  rrt_result = RRTDone num | RRTStop num num rrt_fault
End

Definition rrt_check_def:
  rrt_check fits advance allow (pc:num) row =
    if ~fits pc row then INL RRTOffer else
    if ~allow pc row then INL RRTPermission else
    case advance pc row of NONE => INL RRTTransition | SOME v => INR (v:num)
End

Definition rrt_drive_def:
  rrt_drive fits advance allow n pc [] = RRTDone pc /\
  rrt_drive fits advance allow n pc (row::t) =
    case rrt_check fits advance allow pc row of
      INL why => RRTStop n pc why
    | INR next => rrt_drive fits advance allow (SUC n) next t
End

Theorem rrt_chunks:
  !pre n pc. rrt_drive fits adv allow n pc (pre ++ rest) =
    case rrt_drive fits adv allow n pc pre of
      RRTDone v => rrt_drive fits adv allow (n + LENGTH pre) v rest
    | RRTStop i u why => RRTStop i u why
Proof
  Induct >> simp[rrt_drive_def] >> rpt gen_tac >>
  Cases_on `rrt_check fits adv allow pc h` >> simp[ADD_CLAUSES]
QED

(* The cut-independent typed path records which controls produced these
   offers. Equal offer tags can occur at different controls of one run. *)
Definition rrt_path_def:
  rrt_path fits adv (pc:num) [] = SOME (pc,[]) /\
  rrt_path fits adv pc (row::t) =
    if ~fits pc row then NONE else
    case adv pc row of NONE => NONE | SOME v =>
      case rrt_path fits adv v t of NONE => NONE | SOME (u,used) =>
        SOME (u,(pc,row)::used)
End

Theorem rrt_accept:
  !t pc n u. rrt_drive fits adv allow n pc t = RRTDone u <=>
    ?used. rrt_path fits adv pc t = SOME(u,used) /\ EVERY (λ(s,m). allow s m) used
Proof
  Induct >> simp[rrt_drive_def,rrt_path_def] >> rpt gen_tac >>
  simp[rrt_drive_def,rrt_path_def,rrt_check_def] >>
  Cases_on `fits pc h` >> simp[] >> Cases_on `allow pc h` >> simp[] >>
  Cases_on `adv pc h` >> simp[] >> Cases_on `rrt_path fits adv x t` >> simp[] >>
  PairCases_on `x'` >> simp[] >> metis_tac[]
QED

Theorem rrt_recut:
  rrt_drive fits adv permit 0 pc t = RRTDone u /\ rrt_path fits adv pc t = SOME(u,used) ==>
  (rrt_drive fits adv fresh 0 pc t = RRTDone u <=>
    !s row. MEM (s,row) used ==> fresh s row)
Proof simp[rrt_accept,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem rrt_first_stop:
  !t pc n i state why. rrt_drive fits adv allow n pc t = RRTStop i state why <=>
    ?pre row tail. t = pre ++ row::tail /\ i = n + LENGTH pre /\
      rrt_drive fits adv allow n pc pre = RRTDone state /\
      rrt_check fits adv allow state row = INL why
Proof
  Induct >- simp[rrt_drive_def] >>
  rpt gen_tac >> eq_tac
  >- (simp[rrt_drive_def] >> Cases_on `rrt_check fits adv allow pc h` >> simp[]
      >- (strip_tac >> gvs[rrt_drive_def]) >>
      strip_tac >>
      qexistsl_tac [`h::pre`,`row`,`tail`] >> gvs[rrt_drive_def,ADD_CLAUSES,ADD_COMM]) >>
  strip_tac >> qpat_x_assum `h::t = _` SUBST1_TAC >>
  simp[rrt_chunks,rrt_drive_def]
QED

Definition rrt_fits_def:
  rrt_fits code pc (RRMsg expected tag words) = (rr_offer code pc = SOME expected)
End

Definition rrt_scan_def:
  rrt_scan code allow offset pc tape =
    rrt_drive (rrt_fits code) (rr_advance code) allow offset pc tape
End

Definition rrt_start_def:
  rrt_start code allow entry tape =
    if rr_valid code /\ entry < LENGTH code then rrt_scan code allow 0 entry tape
    else RRTStop 0 entry RRTImage
End

(* An already admitted journal can be replayed structurally after restart.
   An independent custodian can instead name the exact control/message pairs
   it will accept, including payload values at the same offer and arity. *)
Definition rrt_replay_def:
  rrt_replay code entry tape = rrt_start code (λpc msg. T) entry tape
End

Definition rrt_audit_def:
  rrt_audit code entry allowed tape =
    rrt_start code (λpc msg. MEM (pc,msg) allowed) entry tape
End

Theorem rrt_audit_exact:
  rrt_audit code entry allowed tape = RRTDone pc <=>
    rr_valid code /\ entry < LENGTH code /\
    ?used. rrt_path (rrt_fits code) (rr_advance code) entry tape = SOME (pc,used) /\
           set used SUBSET set allowed
Proof
  Cases_on `rr_valid code` >> Cases_on `entry < LENGTH code` >>
  simp[rrt_audit_def,SUBSET_DEF,rrt_start_def,rrt_scan_def,rrt_accept,EVERY_MEM,FORALL_PROD]
QED

Theorem rrt_replay_exact:
  rrt_replay code entry tape = RRTDone pc <=>
    rr_valid code /\ entry < LENGTH code /\
    ?used. rrt_path (rrt_fits code) (rr_advance code) entry tape = SOME (pc,used)
Proof
  Cases_on `rr_valid code` >> Cases_on `entry < LENGTH code` >>
  simp[rrt_replay_def,rrt_start_def,rrt_scan_def,rrt_accept,EVERY_MEM,FORALL_PROD]
QED

Theorem rrt_whitelist_recut:
  rrt_audit code entry old tape = RRTDone pc ==>
  ?used. rrt_path (rrt_fits code) (rr_advance code) entry tape = SOME(pc,used) /\
    !fresh. (rrt_audit code entry fresh tape = RRTDone pc <=> set used SUBSET set fresh)
Proof simp[rrt_audit_exact] >> strip_tac >> metis_tac[SOME_11,PAIR_EQ]
QED

Theorem rrt_prefix_then_future:
  rrt_start code allow entry old = RRTDone pc ==>
  rrt_start code allow entry (old ++ future) =
    rrt_scan code allow (LENGTH old) pc future
Proof
  simp[rrt_start_def,rrt_scan_def] >> rw[] >> simp[rrt_chunks]
QED

Theorem rrt_scan_first_stop:
  rrt_scan code allow n pc t = RRTStop i state why <=>
    ?pre row tail. t = pre ++ row::tail /\ i = n + LENGTH pre /\
      rrt_scan code allow n pc pre = RRTDone state /\
      rrt_check (rrt_fits code) (rr_advance code) allow state row = INL why
Proof simp[rrt_scan_def,rrt_first_stop]
QED

Theorem rrt_claimed_event:
  rrt_scan code allow n pc [RRMsg required tag words] = RRTDone target <=>
    rr_offer code pc = SOME required /\ allow pc (RRMsg required tag words) /\
    ?name event edges. oEL pc code = SOME (RRNode name event edges) /\
      ALOOKUP edges tag = SOME (LENGTH words,target)
Proof
  simp[rrt_scan_def,rrt_drive_def,rrt_check_def,rrt_fits_def] >>
  Cases_on `oEL pc code` >> simp[rr_offer_def,rr_advance_def] >>
  Cases_on `x` >> simp[rr_reply_def] >>
  BasicProvers.every_case_tac >> gvs[] >> metis_tac[]
QED

Theorem rrt_rows:
  !t pc endpc used. rrt_path fits adv pc t = SOME(endpc,used) ==> MAP SND used = t
Proof
  Induct >> simp[rrt_path_def] >> rpt gen_tac >>
  Cases_on `fits pc h` >> simp[] >>
  Cases_on `adv pc h` >> simp[] >> Cases_on `rrt_path fits adv x t` >> simp[] >>
  PairCases_on `x'` >> simp[] >> strip_tac >> gvs[] >> metis_tac[]
QED
