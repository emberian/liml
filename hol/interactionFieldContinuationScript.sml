Theory interactionFieldContinuation
Ancestors replyProtocol replyProtocolCut replyProtocolDepth dependentFrameDemand
          residentChecker residentCalculus requestTransport list pair option pred_set arithmetic

(* A complete observation includes the control at the end of the finite
   experiment, its lexical environment, and the live field or return there.
   A successful walk alone does not pay for inspection of that final head. *)
Definition ifc_path_def:
  ifc_path st past xs q ws head need <=>
    ?reads peek. rp_walk st (past ++ xs) = SOME ((q,ws),reads) /\
      rp_peek q ws = (head,peek) /\ need = reads ++ peek
End

Definition ifc_visible_def:
  ifc_visible st past fs xs q ws head <=>
    rp_receive (rc_admits fs) st (past ++ xs) = SOME (q,ws) /\
    rp_live (rc_admits fs) q ws = SOME head
End

Definition ifc_safe_def:
  ifc_safe st past fs P <=>
    !xs q ws head. ifc_visible st past fs xs q ws head ==> P xs q ws head
End

Theorem ifc_visible_exact:
  ifc_visible st past fs xs q ws head <=>
    ?need. ifc_path st past xs q ws head need /\ set need SUBSET set fs
Proof
  simp[ifc_visible_def,ifc_path_def,rp_receive_exact,rp_peek_live] >>
  Cases_on `rp_walk st (past ++ xs)` >> simp[] >> PairCases_on `x` >>
  Cases_on `rp_peek q ws` >> simp[] >> rw[] >> metis_tac[]
QED

Theorem ifc_unique:
  ifc_path st past xs q ws head need /\ ifc_path st past xs r us h more ==>
    q = r /\ ws = us /\ head = h /\ need = more
Proof simp[ifc_path_def] >> rpt strip_tac >> gvs[]
QED

Theorem ifc_at_cut:
  ifc_path st past xs q ws head need ==>
    (ifc_visible st past fs xs q ws head <=> set need SUBSET set fs)
Proof metis_tac[ifc_visible_exact,ifc_unique]
QED

(* Split the journal at the pin. Evidence consumed before capture remains a
   precondition for seeing anything through it at the receiving cut. *)
Theorem ifc_resume:
  rp_walk st past = SOME (mid,old) ==>
  (ifc_path st past xs q ws head need <=>
    ?later. ifc_path mid [] xs q ws head later /\ need = old ++ later)
Proof
  strip_tac >> simp[ifc_path_def,rp_walk_append,rp_walk_def] >>
  Cases_on `rp_walk mid xs` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `rp_peek q ws` >> simp[] >> metis_tac[APPEND_ASSOC]
QED

(* Every possible suffix has a finite depth bound. Numerals sent at each
   input range over all naturals, so this bound does not bound the width. *)
Theorem ifc_depth:
  ifc_path (p,vs) past xs q ws head need ==>
    LENGTH past + LENGTH xs + rpd_depth q <= rpd_depth p
Proof simp[ifc_path_def] >> rpt strip_tac >> drule rpd_remainder >> simp[]
QED

Theorem ifc_lexical_control:
  rp_check_code G p /\ rc_sem_env (rc_admits fs) G (rq_env vs) /\
  ifc_visible (p,vs) past fs xs q ws head ==>
  ?D. rp_check_code (D ++ G) q /\ rc_sem_env (rc_admits fs) (D ++ G) (rq_env ws) /\
    LENGTH D = LENGTH past + LENGTH xs /\ ws = REVERSE xs ++ REVERSE past ++ vs /\
    case head of
      RPValue A v => cv_wft (rc_admits fs) (D ++ G) A /\ rc_sem_type (rc_admits fs) (rq_env ws) A v
    | RPField A tail => rp_check_code (A::(D ++ G)) tail
Proof
  simp[ifc_visible_def] >> rpt strip_tac >>
  drule_all rp_cut_receive >> strip_tac >> qexists_tac `D` >> fs[] >>
  Cases_on `head` >> simp[] >> metis_tac[rp_cut_value,rp_field_shape]
QED

Theorem ifc_support_change:
  ifc_path st past xs q ws head need ==>
  (~ifc_visible st past base xs q ws head /\ ifc_visible st past fresh xs q ws head <=>
    df_missing base need <> [] /\ set need SUBSET set fresh)
Proof metis_tac[ifc_at_cut,df_missing_empty]
QED

(* Universal safety at a growing cut factors into inherited obligations
   and precisely the successful paths that still owed evidence at the pin. *)
Theorem ifc_growth:
  set base SUBSET set fresh ==>
  (ifc_safe st past fresh P <=>
    ifc_safe st past base P /\
    !xs q ws head need. ifc_path st past xs q ws head need /\
      df_missing base need <> [] /\ set need SUBSET set fresh ==> P xs q ws head)
Proof
  simp[ifc_safe_def,ifc_visible_exact,df_missing_empty] >>
  metis_tac[SUBSET_TRANS]
QED

(* For arbitrary cuts the strongest old invariant is old reachability
   itself. It separates the cuts whenever a journal has a newly payable
   guard, witness, or terminal observation. *)
Theorem ifc_all_predicates:
  (!P. ifc_safe st past base P ==> ifc_safe st past fresh P) <=>
  !xs q ws head need. ifc_path st past xs q ws head need /\ set need SUBSET set fresh ==>
      set need SUBSET set base
Proof
  eq_tac
  >- (strip_tac >>
      first_x_assum (qspec_then `ifc_visible st past base` mp_tac) >>
      simp[ifc_safe_def] >> metis_tac[ifc_at_cut]) >>
  simp[ifc_safe_def,ifc_visible_exact] >> metis_tac[]
QED

(* Each violating structural path gives one finite least repair relative to
   the old cut. A gift breaks safety precisely when it contains one such
   support. Distinct paths can have incomparable least repairs. *)
Theorem ifc_bad_gift:
  ~ifc_safe st past (gift ++ base) P <=>
  ?xs q ws head need. ifc_path st past xs q ws head need /\ ~P xs q ws head /\
     set (df_missing base need) SUBSET set gift
Proof
  simp[ifc_safe_def,ifc_visible_exact,GSYM df_missing_least,df_missing_empty] >>
  metis_tac[]
QED

Theorem ifc_least_repair:
  ifc_path st past xs q ws head need ==>
  (ifc_visible st past (gift ++ base) xs q ws head <=>
   set (df_missing base need) SUBSET set gift)
Proof metis_tac[ifc_at_cut,df_missing_empty,df_missing_least]
QED

Theorem ifc_necessary_row:
  ifc_path st past xs q ws head need /\ MEM fact (df_missing base need) ==>
    ~ifc_visible st past (FILTER (λa. a <> fact) (df_missing base need) ++ base) xs q ws head
Proof
  strip_tac >>
  `~(set (df_missing base need) SUBSET
     set (FILTER (λa. a <> fact) (df_missing base need)))`
    by (simp[SUBSET_DEF,MEM_FILTER] >> metis_tac[]) >>
  metis_tac[ifc_least_repair]
QED

(* The old predicate can itself change interpretation at the new cut.
   On shared paths its evidence must entail the new observation predicate.
   Each newly funded path instead demands a fresh proof of that predicate.
   Revoked paths create no target obligation. *)
Theorem ifc_contextual_transport:
  ifc_safe st past base P ==>
  (ifc_safe st past fresh Q <=>
    (!xs q ws head need. ifc_path st past xs q ws head need /\
        set need SUBSET set base /\ set need SUBSET set fresh ==>
        (P xs q ws head ==> Q xs q ws head)) /\
    (!xs q ws head need. ifc_path st past xs q ws head need /\
        df_missing base need <> [] /\ set need SUBSET set fresh ==> Q xs q ws head))
Proof
  simp[ifc_safe_def,ifc_visible_exact,df_missing_empty] >> metis_tac[]
QED
