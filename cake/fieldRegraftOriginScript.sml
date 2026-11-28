Theory fieldRegraftOrigin
Ancestors
  fieldRegraftService fieldRegraftFlight fieldRegraftWalk
  replyProtocolService replyProtocolCut replyProtocol dependentFrameDemand dependentFrame
  requestTransport residentChecker residentCalculus list pred_set

Theorem frg_wire_at_cut:
  frg_flight flight a = SOME (G,env,orig,r,need) /\ set need SUBSET set fs ==>
  rp_wire (rp_packet fs [] (rp_archive a past p flight)) =
    rp_present G env fs a past p flight r
Proof simp[rp_packet_decodes] >> metis_tac[frg_resume_funded,APPEND_NIL]
QED

Theorem frg_old_wire_wait:
  frg_flight flight a = SOME (G,env,orig,r,need) /\ rp_check_code G p /\
  frg_path env p past = SOME (T,support) /\ set (need ++ support) SUBSET set hist ==>
  ?A. rp_inspect G env p past hist = RPWait A /\
    rp_wire (rp_packet hist [] (rp_archive a past p flight)) =
      8 :: (r ++ rp_address (REVERSE past ++ env) A ++ rp_archive a past p flight)
Proof
  strip_tac >> fs[] >>
  `?A. rp_inspect G env p past hist = RPWait A` by metis_tac[frg_path_wait] >>
  qexists_tac `A` >> simp[] >>
  drule_all frg_wire_at_cut >> simp[rp_present_def]
QED

(* The common origin does not identify either leg's destination, pushed
   warrant, delivered answer, callback result or complete clock word. *)
Theorem frg_shared_receipts:
  frg_flight flight a = SOME (G,env,orig,r,need) /\ set need SUBSET set hist /\
  frg_flight target b = SOME (H,ws,orig,s,more) /\ set more SUBSET set fs ==>
  ?k src w pulled dst c pushed delivered v dst' c' pushed' delivered' v'.
    orig = [k;src;w;pulled] /\
    r = [1;k;src;dst;c;w;pushed;pulled;delivered;v] /\
    s = [1;k;src;dst';c';w;pushed';pulled;delivered';v'] /\
    MEM (src,k,w) hist /\ MEM (2+src,k,pulled) hist /\
    MEM (src,k,w) fs /\ MEM (2+src,k,pulled) fs /\
    MEM (dst,k,pushed) hist /\ MEM (2+dst,k,delivered) hist /\
    MEM (dst',k,pushed') fs /\ MEM (2+dst',k,delivered') fs
Proof
  strip_tac >>
  qpat_assum `frg_flight flight a = _` (fn th =>
    qpat_assum `set need SUBSET set hist` (fn ok =>
      strip_assume_tac (MATCH_MP frg_flight_typed_at_cut (CONJ th ok)))) >>
  qpat_assum `frg_flight target b = _` (fn th =>
    qpat_assum `set more SUBSET set fs` (fn ok =>
      strip_assume_tac (MATCH_MP frg_flight_typed_at_cut (CONJ th ok)))) >>
  gvs[] >> metis_tac[]
QED

(* The archived checkpoint is an output of the historical worker. Regraft
   success returns the receiving worker's output for the mapped fields. *)
Theorem frg_native_origin:
  frg_serve hist fs program a past p flight b q target = 40::payload ==>
  ?G env H ws orig r s need more ys fieldDebt flag support A.
    frg_flight flight a = SOME (G,env,orig,r,need) /\ set need SUBSET set hist /\
    frg_flight target b = SOME (H,ws,orig,s,more) /\ set more SUBSET set fs /\
    frw_walk program 0 r s (p,env) (q,ws) past = FRWMoved ys fieldDebt /\
    rp_inspect G env p past hist = RPWait A /\
    rp_wire (rp_packet hist [] (rp_archive a past p flight)) =
      8 :: (r ++ rp_address (REVERSE past ++ env) A ++ rp_archive a past p flight) /\
    payload = LENGTH ys :: (ys ++ rp_wire (rp_packet fs [] (rp_archive b ys q target))) /\
    rp_check_code H q /\ frg_path ws q ys = SOME (flag,support) /\ set support SUBSET set fs /\
    rc_sem_env (rc_admits fs) H (rq_env ws)
Proof
  rewrite_tac[frg_serve_success_iff] >> strip_tac >>
  `?A. rp_inspect G env p past hist = RPWait A /\
       rp_wire (rp_packet hist [] (rp_archive a past p flight)) =
       8::(r ++ rp_address (REVERSE past ++ env) A ++ rp_archive a past p flight)`
    by metis_tac[frg_old_wire_wait] >>
  qexistsl_tac [`G`,`env`,`H`,`ws`,`origin`,`r`,`s`,`need`,`more`,
                 `ys`,`ds`,`flag`,`support`,`A`] >>
  fs[] >> metis_tac[frg_wire_at_cut,frg_flight_typed_at_cut]
QED

(* A ground yield carries a type tag, root, key and result after the receipt.
   Read that closed address directly, regardless of the syntax of its terms. *)
Theorem frg_ground_yield_at_cut:
  rc_sem_env (rc_admits fs) G (rq_env ws) /\
  rp_present G ws fs answer ys p flight receipt = 9 :: (receipt ++ [1;root;key;v]) ==>
  MEM (root,key,v) fs
Proof
  Cases_on `rp_inspect G ws p ys fs` >>
  simp[rp_present_def,df_facts_report_def] >>
  Cases_on `r` >> simp[rp_address_def] >> strip_tac >>
  drule_all rp_yield_typed >> gvs[rc_sem_type_def,rc_admits_def]
QED

Theorem frg_target_present_at_cut:
  rp_check_code G p /\ rc_sem_env (rc_admits fs) G (rq_env ws) /\
  frg_path ws p ys = SOME (flag,support) /\ set support SUBSET set fs ==>
  (flag /\ ?A. rp_inspect G ws p ys fs = RPWait A /\
      rp_present G ws fs answer ys p flight receipt =
        8 :: (receipt ++ rp_address (REVERSE ys ++ ws) A ++ rp_archive answer ys p flight)) \/
  (~flag /\ ?A v. rp_inspect G ws p ys fs = RPYield A v /\
      rp_present G ws fs answer ys p flight receipt =
        9 :: (receipt ++ rp_address (REVERSE ys ++ ws) A ++ [v]) /\
      !root key. rp_address (REVERSE ys ++ ws) A = [1;root;key] ==> MEM (root,key,v) fs)
Proof
  strip_tac >>
  Cases_on `rp_walk (p,ws) ys` >> gvs[frg_path_def] >>
  PairCases_on `x` >> fs[LET_THM] >>
  Cases_on `rp_peek x0 x1` >> Cases_on `q` >>
  gvs[rp_present_def,rp_view_def,df_missing_empty,NULL_EQ,LET_THM] >>
  rpt strip_tac >>
  irule (GEN_ALL frg_ground_yield_at_cut) >>
  goal_assum (first_assum o mp_then Any mp_tac) >>
  qexistsl_tac [`0`,`[]`,`p`,`[]`,`ys`] >>
  simp[rp_present_def,rp_view_def,df_missing_empty,NULL_EQ,LET_THM]
QED

(* Both workers reproduce their own receipt, with the same four origin
   words. For a ground yield the returned triple belongs to the receiving
   cut, including when its key depends on the newly mapped fields. *)
Theorem frg_both_worker_outputs:
  frg_serve hist fs program a past p flight b q target = 40::payload ==>
  ?ys env ws A k src w pulled d c pushed delivered v d' c' pushed' delivered' v'.
    let oldR = [1;k;src;d;c;w;pushed;pulled;delivered;v] ;
        newR = [1;k;src;d';c';w;pushed';pulled;delivered';v'] ;
        newOut = rp_wire (rp_packet fs [] (rp_archive b ys q target))
    in rp_wire (rp_packet hist [] (rp_archive a past p flight)) =
         8::(oldR ++ rp_address (REVERSE past ++ env) A ++ rp_archive a past p flight) /\
       payload = LENGTH ys :: (ys ++ newOut) /\
       ((?D. newOut = 8::(newR ++ rp_address (REVERSE ys ++ ws) D ++ rp_archive b ys q target)) \/
        (?D result. newOut = 9::(newR ++ rp_address (REVERSE ys ++ ws) D ++ [result]) /\
          !root key. rp_address (REVERSE ys ++ ws) D = [1;root;key] ==> MEM (root,key,result) fs))
Proof
  strip_tac >> drule frg_native_origin >> strip_tac >>
  mp_tac (SPEC_ALL frg_shared_receipts) >> impl_tac >- simp[] >> strip_tac >>
  `rp_wire (rp_packet fs [] (rp_archive b ys q target)) =
     rp_present H ws fs b ys q target s` by metis_tac[frg_wire_at_cut] >>
  qexistsl_tac [`ys`,`env`,`ws`,`A`,`k`,`src`,`w`,`pulled`,`dst`,`c`,`pushed`,
    `delivered`,`v`,`dst'`,`c'`,`pushed'`,`delivered'`,`v'`] >>
  simp[LET_THM] >>
  drule_all (Q.INST [`answer` |-> `b:num`, `flight` |-> `target:num list`,
                    `receipt` |-> `s:num list`] frg_target_present_at_cut) >>
  disch_then (qspecl_then [`target`,`s`,`b`] strip_assume_tac) >> gvs[] >> metis_tac[]
QED
