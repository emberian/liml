Theory interactionFieldRegraft
Ancestors interactionFieldDialogue interactionFieldExpressive replyExperimentMachineUniversal
  replyExperimentMachine framedAdaptive framedFuture fieldRegraftExecution fieldRegraftFusion
  fieldRegraftOrigin fieldRegraftService fieldRegraftFlight fieldRegraftWords replyProtocolService
  replyAdaptiveCuts replyAdaptive replyProtocolObservation replyProtocolCut holeFutureWords
  fieldRegraftWalk dependentFrameDemand list option pred_set pair

(* Submit to exactly the address observed by reopening this ordinary
   archive through the translated opcode-32 closure. *)
Definition ifr_submit_def:
  ifr_submit r frame fs x <=>
    ?addr. rem_screen r frame ([],fs) (RPOOpen (RPOField addr)) /\ rpa_admits fs addr x
End

Definition ifr_preserves_def:
  ifr_preserves r left hist s right fs <=>
    !gift P. (!x. ifr_submit r left (gift ++ hist) x ==> P x) ==>
             (!x. ifr_submit s right (gift ++ fs) x ==> P x)
End

(* The old address is unrestricted, or the destination asks for the same
   ground membership and starts with no extra member. No other pair of
   finite starting databases can satisfy naturality for every gift. *)
Theorem ifr_address_transport:
  (!gift x. rpa_admits (gift ++ fs) dst x ==> rpa_admits (gift ++ (hist:(num # num # num) list)) src x) <=>
  src = NONE \/ (src = dst /\ !x. rpa_admits fs dst x ==> rpa_admits hist src x)
Proof
  Cases_on `src` >> simp[] >> PairCases_on `x` >>
  Cases_on `dst` >> simp[]
  >- (qexistsl_tac [`[]`,`ife_fresh hist`] >> simp[ife_fresh]) >>
  PairCases_on `x` >> simp[] >> eq_tac
  >- (strip_tac >> conj_tac
      >- (first_x_assum (qspecl_then [`[(x0',x1',ife_fresh hist)]`,`ife_fresh hist`] mp_tac) >>
          simp[ife_fresh] >> metis_tac[]) >>
      first_x_assum (qspec_then `[]` mp_tac) >> simp[]) >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Definition ifr_open_def:
  ifr_open frame fs G env p past r addr <=>
    rem_read frame fs = SOME(G,env,p,past,r) /\
    rpa_pin G env p past ([],fs) = RPOOpen (RPOField addr)
End

Triviality ifr_gift_screen:
  !d. rpo_at fs d = RPOOpen e ==> rpo_at (gift ++ fs) d = RPOOpen e
Proof
  Cases >> simp[rpo_at_def] >> PairCases_on `x` >> simp[rpo_at_def,LET_THM] >>
  rw[] >> fs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

Triviality ifr_read_gift:
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  rem_read frame (gift ++ fs) = SOME(G,env,p,past,r)
Proof simp[rem_read_exact,SUBSET_DEF] >> metis_tac[MEM_APPEND]
QED

Triviality ifr_screen_read:
  rem_read frame fs = SOME(G,env,p,past,r) ==>
  (rem_screen r frame (xs,fs) seen <=> seen = rpa_pin G env p past (xs,fs))
Proof simp[rem_read_exact] >> rpt strip_tac >> gvs[] >> metis_tac[rem_screen_exact]
QED

Theorem ifr_submit_future:
  ifr_open frame fs G env p past r addr ==>
  (ifr_submit r frame (gift ++ fs) x <=> rpa_admits (gift ++ fs) addr x)
Proof
  simp[ifr_open_def] >> strip_tac >>
  `rpa_pin G env p past ([],gift ++ fs) = RPOOpen (RPOField addr)` by
    (fs[rpa_pin_def] >> metis_tac[ifr_gift_screen]) >>
  `rem_read frame (gift ++ fs) = SOME(G,env,p,past,r)` by metis_tac[ifr_read_gift] >>
  `!seen. rem_screen r frame ([],gift ++ fs) seen <=> seen = RPOOpen (RPOField addr)`
      by metis_tac[ifr_screen_read] >>
  simp[ifr_submit_def]
QED

Theorem ifr_predicates:
  ifr_open left hist G env p past r src /\ ifr_open right fs H ws q ys s dst ==>
  (ifr_preserves r left hist s right fs <=>
   src = NONE \/ (src = dst /\ !x. rpa_admits fs dst x ==> rpa_admits hist src x))
Proof
  strip_tac >>
  `!gift x. (ifr_submit r left (gift ++ hist) x <=> rpa_admits (gift ++ hist) src x) /\
            (ifr_submit s right (gift ++ fs) x <=> rpa_admits (gift ++ fs) dst x)` by metis_tac[ifr_submit_future] >>
  simp[ifr_preserves_def,GSYM ifr_address_transport] >> eq_tac >> strip_tac
  >- (rpt gen_tac >> first_x_assum (qspecl_then [`gift`,`rpa_admits (gift ++ hist) src`] mp_tac) >>
      metis_tac[]) >> metis_tac[]
QED

Triviality ifr_funded_offer:
  frf_funded fs f a p xs G env origin r need /\ frg_issued f ==>
  ?addr. ifr_open (rp_archive a xs p f) fs G env p xs r addr /\
    rp_wire (rp_packet fs [] (rp_archive a xs p f)) =
       8::(r ++ hfw_address addr ++ rp_archive a xs p f)
Proof
  simp[frf_funded_def] >> strip_tac >>
  `?A. rp_inspect G env p xs fs = RPWait A` by metis_tac[frg_path_wait] >>
  qexists_tac `rpo_address (REVERSE xs ++ env) A` >>
  simp[ifr_open_def,rpa_pin_def,rpo_adequate,rem_read_exact] >>
  conj_tac >- metis_tac[] >>
  `rpa_pin G env p xs ([],fs) = RPOOpen (RPOField (rpo_address (REVERSE xs ++ env) A))`
      by simp[rpa_pin_def,rpo_adequate] >>
  metis_tac[ffa_emitted_continuation,APPEND_NIL]
QED

(* The word list is the destination checkpoint carried by operation 36.
   Both sides name the same authenticated origin but can have different
   receipt clocks and different environment-evaluated field addresses. *)
Theorem ifr_native_handoff:
  frg_issued fa /\ frg_issued fb /\
  AppReturns (LIST_TYPE NUM (36::frg_packet hist fs prog a xs p fa b q fb))
    vat_wire_v (LIST_TYPE NUM (frg_success ys (8::words))) ==>
  ?G env H ws origin r s an bn src dst derived.
    frg_flight fa a = SOME(G,env,origin,r,an) /\
    frg_flight fb b = SOME(H,ws,origin,s,bn) /\
    frw_walk prog 0 r s (p,env) (q,ws) xs = FRWMoved ys derived /\
    ifr_open (rp_archive a xs p fa) hist G env p xs r src /\
    ifr_open (rp_archive b ys q fb) fs H ws q ys s dst /\
    words = s ++ hfw_address dst ++ rp_archive b ys q fb /\
    (ifr_preserves r (rp_archive a xs p fa) hist s (rp_archive b ys q fb) fs <=>
      src = NONE \/ (src = dst /\ !x. rpa_admits fs dst x ==> rpa_admits hist src x)) /\
    ((!plan seen screens.
        (rem_play r (rp_archive a xs p fa) ([],hist) seen plan screens <=>
         rem_play s (rp_archive b ys q fb) ([],fs) seen plan screens)) <=>
      rac_same (rpa_pin G env p xs) ([],hist) (rpa_pin H ws q ys) ([],fs))
Proof
  strip_tac >>
  `frg_serve hist fs prog a xs p fa b q fb = frg_success ys (8::words)`
    by metis_tac[translated_frg_packet] >>
  drule frf_open_handoff >> strip_tac >>
  `?src. ifr_open (rp_archive a xs p fa) hist G av p xs ra src /\
       rp_wire (rp_packet hist [] (rp_archive a xs p fa)) =
       8::(ra ++ hfw_address src ++ rp_archive a xs p fa)` by metis_tac[ifr_funded_offer] >>
  `?dst. ifr_open (rp_archive b ys q fb) fs H bv q ys rb dst /\
       rp_wire (rp_packet fs [] (rp_archive b ys q fb)) =
       8::(rb ++ hfw_address dst ++ rp_archive b ys q fb)` by metis_tac[ifr_funded_offer] >>
  qexistsl_tac [`G`,`av`,`H`,`bv`,`anch`,`ra`,`rb`,`an`,`bn`,`src`,`dst`,`ds`] >>
  fs[frf_funded_def] >> gvs[] >> simp[] >>
  metis_tac[ifr_predicates,ifr_open_def,rem_funded_equivalence]
QED

(* When a clock or a transformed prefix changes the evaluated field key,
   one concrete fact suffices to distinguish admission on the two pins. *)
Theorem ifr_shifted_probe:
  ifr_open left hist G env p xs r (SOME (a,k)) /\
  ifr_open right fs H ws q ys s (SOME (b,j)) /\ (a,k) <> (b,j) ==>
  let x = ife_fresh hist; gift = [(b,j,x)] in
    ifr_submit s right (gift ++ fs) x /\ ~ifr_submit r left (gift ++ hist) x
Proof
  strip_tac >>
  `!gift x. (ifr_submit r left (gift ++ hist) x <=> rpa_admits (gift ++ hist) (SOME (a,k)) x) /\
            (ifr_submit s right (gift ++ fs) x <=> rpa_admits (gift ++ fs) (SOME (b,j)) x)`
    by metis_tac[ifr_submit_future] >>
  first_x_assum (qspecl_then [`[(b,j,ife_fresh hist)]`,`ife_fresh hist`] mp_tac) >>
  simp[LET_THM,ife_fresh] >>
  metis_tac[]
QED

(* A successful flight may change clocks and the destination field key.
   Its source anchor is authenticated independently on both legs; changing
   that anchor refuses the graft before inspecting target field evidence. *)
Theorem ifr_changed_origin:
  frg_issued fa /\ frg_issued fb /\ frf_funded hist fa a p xs G env original r an /\
  frg_flight fb b = SOME(H,ws,different,s,bn) /\ original <> different ==>
  AppReturns (LIST_TYPE NUM (36::frg_packet hist fs prog a xs p fa b q fb))
    vat_wire_v (LIST_TYPE NUM [41;3])
Proof simp[translated_frg_packet,frf_funded_def] >> rpt strip_tac >>
  simp[frg_serve_def,LET_THM,NULL_EQ,df_missing_empty]
QED

(* A currently identical pair of invitations can still diverge after the
   next answer. Every later test decomposes into this admission comparison
   and tests of the two actual residual continuations, for each paid input. *)
Theorem ifr_all_experiments:
  ifr_open left hist G env p xs r src /\ ifr_open right fs H ws q ys s dst ==>
  ((!plan seen screens. rem_play r left ([],hist) seen plan screens <=>
                        rem_play s right ([],fs) seen plan screens) <=>
   src = dst /\ (!x. rpa_admits hist src x <=> rpa_admits fs dst x) /\
   !gift x. rpa_admits (gift ++ hist) src x ==>
     rac_same (rpa_pin G env p xs) ([x],gift ++ hist)
              (rpa_pin H ws q ys) ([x],gift ++ fs))
Proof
  simp[ifr_open_def] >> strip_tac >>
  `!gift. rpa_pin G env p xs ([],gift ++ hist) = RPOOpen (RPOField src) /\
          rpa_pin H ws q ys ([],gift ++ fs) = RPOOpen (RPOField dst)`
    by (fs[rpa_pin_def] >> metis_tac[ifr_gift_screen]) >>
  qpat_assum `rem_read left hist = _` (fn l =>
    qpat_assum `rem_read right fs = _` (fn r =>
      rewrite_tac[GSYM (MATCH_MP rem_funded_equivalence (CONJ l r))])) >>
  CONV_TAC (LAND_CONV (REWR_CONV rac_round_exact)) >>
  simp[rac_round_def,FORALL_AND_THM,
       SIMP_RULE (srw_ss()) [] (Q.INST [`ds` |-> `[]`] rac_minimum_domain)] >>
  Cases_on `src = dst` >> gvs[]
QED
