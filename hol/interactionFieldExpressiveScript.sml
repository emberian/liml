Theory interactionFieldExpressive
Ancestors interactionFieldCapacity interactionResidentMount interactionResident interactionResidentLaws interactionResidentStack
  replyAdaptive replyProtocolObservation replyProtocolCut replyProtocol residentCalculus
  requestTransport list rich_list pair option arithmetic pred_set

(* Payload words are in the archive. At the instant a static resident takes
   a transition, only its quoted port, constructor and number of words matter. *)
Theorem ife_static_payload:
  LENGTH xs = LENGTH ys ==>
  rr_advance code pc (RRMsg port tag xs) = rr_advance code pc (RRMsg port tag ys)
Proof
  Cases_on `oEL pc code` >> simp[rr_advance_def] >> Cases_on `x` >> simp[rr_reply_def]
QED

Definition ife_zero_def:
  ife_zero (plan:num,RRMsg port tag xs) = (plan,RRMsg port tag (REPLICATE (LENGTH xs) 0))
End

Definition ife_frame_def:
  ife_frame (receipt,prior,verdict,next) = (ife_zero receipt,prior,verdict,next)
End

Theorem ife_tick_erases:
  irm_tick (rr_advance code) pc (ife_zero rcpt) = irm_tick (rr_advance code) pc rcpt
Proof
  PairCases_on `rcpt` >> Cases_on `rcpt1` >> simp[ife_zero_def,irm_tick_def] >>
  metis_tac[ife_static_payload,LENGTH_REPLICATE]
QED

Theorem ife_static_history:
  !tape pc. irm_history (rr_offer code) (rr_advance code) pc (MAP ife_zero tape) =
    let (frames,last) = irm_history (rr_offer code) (rr_advance code) pc tape in
      (MAP ife_frame frames,last)
Proof
  Induct >> simp[irm_history_thm] >> rpt gen_tac >>
  Cases_on `irm_tick (rr_advance code) pc h` >>
  simp[irm_turn_def,ife_tick_erases] >>
  Cases_on `irm_history (rr_offer code) (rr_advance code) r tape` >> simp[ife_frame_def]
QED

(* Shipment custody is a dependent protocol. Select a depot d, choose an
   manifest ticket from its registry, then present a receipt for the custody
   ledger at d. Returning the receipt retains the selected depot in its type. *)
Definition ife_dispatch_def:
  ife_dispatch registry custody = RPRead RNat
    (RPRead (RGround (RLit registry) (RVar 0))
      (RPRead (RGround (RVar 1) (RLit custody))
        (RPReturn (RGround (RVar 2) (RLit custody)) (RVar 0))))
End

Theorem ife_dispatch_formed:
  rp_check_code [] (ife_dispatch registry custody)
Proof EVAL_TAC
QED

Definition ife_view_def:
  ife_view registry custody (xs,fs) =
    rpo_at fs (rpo_describe [] [] (ife_dispatch registry custody) xs)
End

Theorem ife_first_view:
  ife_view r c ([],fs) = RPOOpen (RPOField NONE)
Proof simp[ife_view_def,rpo_describe_def,ife_dispatch_formed,ife_dispatch_def,rp_walk_def,rpo_at_def,rp_peek_def]
QED

Theorem ife_depot_desc:
  rpo_describe [] [] (ife_dispatch r c) [d] = SOME (RPOField (SOME (r,d)),[])
Proof simp[rpo_describe_def,ife_dispatch_formed,ife_dispatch_def,rp_walk_def,rp_step_def,rp_peek_def,rq_env_def,nub_def]
QED

Theorem ife_lot_desc:
  rpo_describe [] [] (ife_dispatch r c) [d;lot] =
    SOME (RPOField (SOME (d,c)),[(r,d,lot)])
Proof simp[rpo_describe_def,ife_dispatch_formed,ife_dispatch_def,rp_walk_def,rp_step_def,rp_peek_def,rq_env_def,nub_def]
QED

Theorem ife_receipt_desc:
  rpo_describe [] [] (ife_dispatch r c) [d;lot;receipt] =
    SOME (RPOResult (SOME (d,c)) receipt,nub [(r,d,lot);(d,c,receipt)])
Proof simp[rpo_describe_def,ife_dispatch_formed,ife_dispatch_def,rp_walk_def,rp_step_def,rp_peek_def,rq_env_def,nub_def] >> EVAL_TAC
QED

(* The two grounded fields are evidence. This calculus requires natural
   index expressions: substituting a ground witness as the key does not type. *)
Theorem ife_no_implicit_index:
  ~rp_check_code [] (RPRead RNat (RPRead (RGround (RLit r) (RVar 0))
    (RPRead (RGround (RLit c) (RVar 0)) (RPReturn RNat (RLit 0)))))
Proof EVAL_TAC
QED

Definition ife_detector_def:
  ife_detector r c fs d (gift,lot) =
    (LENGTH (rpa_trace (ife_view r c) ([d],fs) [RPADonate gift;RPASend lot]) = 3)
End

Theorem ife_detector_exact:
  ife_detector r c fs d (gift,lot) <=> MEM (r,d,lot) (gift ++ fs)
Proof
  simp[ife_detector_def,rpa_trace_def,rpa_next_def,ife_view_def,ife_depot_desc,rpo_at_def] >> rw[]
QED

(* The only observation needed here is whether both actions completed.
   In particular neither observer sees a rendered ground address. Even a
   saturated finite cut has a fresh possible manifest value. *)
Definition ife_fresh_def:
  ife_fresh (fs:(num # num # num) list) = SUC (MAX_LIST (MAP (SND o SND) fs))
End

Theorem ife_fresh:
  ~MEM (r,d,ife_fresh fs) fs
Proof
  strip_tac >> `MEM (ife_fresh fs) (MAP (SND o SND) fs)`
    by (simp[MEM_MAP] >> qexists_tac `(r,d,ife_fresh fs)` >> simp[]) >>
  drule rich_listTheory.MAX_LIST_PROPERTY >> simp[ife_fresh_def]
QED

Theorem ife_one_gift_separates:
  ife_detector r c fs y ([(r,d,ife_fresh fs)],ife_fresh fs) <=> y = d
Proof simp[ife_detector_exact,ife_fresh]
QED

Theorem ife_separates:
  ifc_separates allowed (ife_detector r c fs)
Proof
  rw[ifc_separates_def] >> qexists_tac `([(r,x,ife_fresh fs)],ife_fresh fs)` >> simp[ife_one_gift_separates]
QED

(* Even an encoder that reads the entire past and chooses any of K residual
   PCs loses an observable future by the first K+1 depot selections. Its
   reader may interpret each later donation and reply jointly at that PC. *)
Theorem ife_capacity_failure:
  ?d. d <= k /\ (case encode d of NONE => T | SOME pc =>
    k <= pc \/ ?experiment. reader pc experiment <> ife_detector r c fs d experiment)
Proof irule ifc_bounded_failure >> simp[ife_separates]
QED

Theorem ife_accepted_collision:
  (!d. d <= k ==> ?pc. encode d = SOME pc /\ pc < k) ==>
  ?x y pc. x < y /\ y <= k /\ pc < k /\ encode x = SOME pc /\ encode y = SOME pc /\
    ife_detector r c fs x ([(r,x,ife_fresh fs)],ife_fresh fs) /\
    ~ife_detector r c fs y ([(r,x,ife_fresh fs)],ife_fresh fs)
Proof
  strip_tac >> drule ifc_bounded_collision >> simp[ife_one_gift_separates] >> metis_tac[prim_recTheory.LESS_NOT_EQ]
QED

(* A shape-preserving RRMsg encoding cannot separate even two selections.
   The same external expected port, tag, and one-word arity are transmitted;
   a quotation of the original receipt remains free to retain its data. *)
Theorem ife_no_static_reader:
  x <> y ==>
  ~(?read. !d. d = x \/ d = y ==>
      ?p. rr_advance code start (RRMsg port tag [d]) = SOME p /\
          !experiment. read p experiment = ife_detector r c fs d experiment)
Proof
  strip_tac >> strip_tac >>
  `rr_advance code start (RRMsg port tag [x]) = rr_advance code start (RRMsg port tag [y])`
    by (irule ife_static_payload >> simp[]) >>
  `!experiment. ife_detector r c fs x experiment = ife_detector r c fs y experiment`
    by metis_tac[SOME_11] >> metis_tac[ife_one_gift_separates]
QED

(* Observation with a specified donation authority. An out-of-scope gift
   is refused uniformly before the observer attempts its common next send. *)
Definition ife_profile_def:
  ife_profile r c fs donors d (gift,lot) <=>
    set gift SUBSET donors /\ ife_detector r c fs d (gift,lot)
End

Theorem ife_fixed_profile:
  ife_profile r c fs donors x = ife_profile r c fs donors y <=>
    x = y \/
    ((!lot. MEM (r,x,lot) fs <=> MEM (r,y,lot) fs) /\
     (!lot. (r,x,lot) IN donors \/ (r,y,lot) IN donors ==> MEM (r,x,lot) fs))
Proof
  Cases_on `x = y` >> simp[] >>
  simp[FUN_EQ_THM,FORALL_PROD,ife_profile_def,ife_detector_exact] >>
  eq_tac >> strip_tac
  >- (`!lot. MEM (r,x,lot) fs <=> MEM (r,y,lot) fs` by
        (gen_tac >> first_x_assum (qspecl_then [`[]`,`lot`] mp_tac) >> simp[]) >>
      conj_tac >- simp[] >> gen_tac >> strip_tac
      >- (qpat_x_assum `!p_1 p_2. _` (qspecl_then [`[(r,x,lot)]`,`lot`] mp_tac) >> simp[])
      >- (qpat_x_assum `!p_1 p_2. _` (qspecl_then [`[(r,y,lot)]`,`lot`] mp_tac) >> simp[])) >>
  rpt gen_tac >> Cases_on `set p_1 SUBSET donors` >> simp[] >>
  fs[SUBSET_DEF] >> metis_tac[]
QED

(* Quantification over all future donations is stable under taking a
   permitted donation now. A receiver can therefore retain a proved merge. *)
Theorem ife_profile_grow:
  set gift SUBSET donors /\ ife_profile r c fs donors x = ife_profile r c fs donors y ==>
    ife_profile r c (gift ++ fs) donors x = ife_profile r c (gift ++ fs) donors y
Proof
  simp[FUN_EQ_THM,FORALL_PROD,ife_profile_def,ife_detector_exact] >> strip_tac >>
  rpt gen_tac >> first_x_assum (qspecl_then [`p_1 ++ gift`,`p_2`] mp_tac) >>
  simp[] >> metis_tac[]
QED

(* Both readings agree after both manifests arrive, provided the receiver
   can make no further donations at any other lot. Before funding, a single
   authorized gift distinguishes the two reads. *)
Theorem ife_saturating_merge:
  x <> y ==>
  let rows = [(r,x,lot);(r,y,lot)] in
    ife_profile r c [] (set rows) x <> ife_profile r c [] (set rows) y /\
    ife_profile r c rows (set rows) x = ife_profile r c rows (set rows) y
Proof simp[ife_fixed_profile] >> metis_tac[]
QED

(* A four-action test separates refusal of the first witness from refusal
   of the receipt after a valid witness. No screen payload is compared. *)
Theorem ife_two_send_trace:
  LENGTH (rpa_trace (ife_view r c) ([d],fs)
    [RPADonate g; RPASend lot; RPADonate h; RPASend u]) =
  if MEM (r,d,lot) (g ++ fs) then
    if MEM (d,c,u) (h ++ g ++ fs) then 5 else 4
  else 2
Proof
  Cases_on `MEM (r,d,lot) g` >> Cases_on `MEM (r,d,lot) fs` >>
  Cases_on `MEM (d,c,u) h` >> Cases_on `MEM (d,c,u) g` >> Cases_on `MEM (d,c,u) fs` >>
  simp[rpa_trace_def,rpa_next_def,ife_view_def,ife_depot_desc,ife_lot_desc,rpo_at_def]
QED

(* Compare the downstream custody fiber once the manifest has gone through.
   Authority and baseline are common to both source histories. *)
Definition ife_custody_def:
  ife_custody c fs donors d (gift,u) <=> set gift SUBSET donors /\ MEM (d,c,u) (gift ++ fs)
End

Theorem ife_custody_exact:
  ife_custody c fs donors x = ife_custody c fs donors y <=>
  x = y \/
    ((!u. MEM (x,c,u) fs <=> MEM (y,c,u) fs) /\
     (!u. (x,c,u) IN donors \/ (y,c,u) IN donors ==> MEM (x,c,u) fs))
Proof
  Cases_on `x = y` >> simp[] >>
  simp[FUN_EQ_THM,FORALL_PROD,ife_custody_def] >> eq_tac >> strip_tac
  >- (`!u. MEM (x,c,u) fs <=> MEM (y,c,u) fs` by
        (gen_tac >> first_x_assum (qspecl_then [`[]`,`u`] mp_tac) >> simp[]) >>
      conj_tac >- simp[] >> gen_tac >> strip_tac
      >- (qpat_x_assum `!p_1 p_2. _` (qspecl_then [`[(x,c,u)]`,`u`] mp_tac) >> simp[])
      >- (qpat_x_assum `!p_1 p_2. _` (qspecl_then [`[(y,c,u)]`,`u`] mp_tac) >> simp[])) >>
  rpt gen_tac >> Cases_on `set p_1 SUBSET donors` >> simp[] >> fs[SUBSET_DEF] >> metis_tac[]
QED

Theorem ife_manifest_stable:
  ife_profile r c fs donors x = ife_profile r c fs donors y /\ x <> y /\ set g SUBSET donors ==>
    (MEM (r,x,lot) (g ++ fs) <=> MEM (r,x,lot) fs)
Proof simp[ife_fixed_profile,SUBSET_DEF] >> metis_tac[]
QED
