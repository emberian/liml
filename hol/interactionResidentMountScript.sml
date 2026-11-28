Theory interactionResidentMount
Ancestors interactionResident interactionResidentLaws interactionNet arithmetic list option pair alist

(* Source mounting runs two independent controls. Routing needs the exposed
   signature; the wire cannot inspect the process's private successors. *)
Definition irm_private_def:
  irm_private (RRPort label event branches) =
    RRNode label event (MAP (λ(tag,arity). (tag,arity,0)) branches)
End

Definition irm_label_def:
  irm_label (RRPort label event branches) = label
End

Definition irm_site_def:
  irm_site wire get (s,wpc) =
    case get s of NONE => NONE | SOME port =>
      case oEL wpc wire of NONE => NONE | SOME row =>
        OPTION_MAP (λv. (port,v)) (ALOOKUP row (irm_label port))
End

Definition irm_expose_def:
  irm_expose (port,v) = rr_expose (irm_private port) v
End

Definition irm_wrap_get_def:
  irm_wrap_get wire get s = OPTION_MAP irm_expose (irm_site wire get s)
End

Definition irm_wrap_advance_def:
  irm_wrap_advance wire get adv (s,wpc) msg =
    case irm_site wire get (s,wpc) of NONE => NONE | SOME (port,v) =>
    case rr_route (irm_private port) v msg of NONE => NONE | SOME (inner,nextw) =>
      OPTION_MAP (λnexts. (nexts,nextw)) (adv s inner)
End

(* This relation applies to source controls of any type. In particular an
   entire independently interpreted inner stack may be under the next wire. *)
Definition irm_implements_def:
  irm_implements get adv good pack code <=>
    !s. good s ==> pack s < LENGTH code /\ get s = rr_offer code (pack s) /\
      !msg. rr_advance code (pack s) msg = OPTION_MAP pack (adv s msg) /\
        !t. adv s msg = SOME t ==> good t
End

Definition irm_erase_def:
  irm_erase (edges : (num # num # num) list) = MAP (λ(k,a,p). (k,a,0n)) edges
End

Triviality irm_private_signature:
  irm_private (rr_signature (RRNode name event edges)) = RRNode name event (irm_erase edges)
Proof
  simp[irm_private_def,rr_signature_def,irm_erase_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[FORALL_PROD]
QED

Triviality irm_erase_signature:
  rr_signature (irm_private (rr_signature n)) = rr_signature n
Proof
  Cases_on `n` >> simp[irm_private_signature,irm_erase_def,rr_signature_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[FORALL_PROD]
QED

Triviality irm_erase_lookup:
  !edges. ALOOKUP (irm_erase edges) tag = OPTION_MAP (λ(a,p). (a,0n)) (ALOOKUP edges tag)
Proof
  Induct >> simp[irm_erase_def] >> gen_tac >> PairCases_on `h` >> fs[irm_erase_def] >> rw[]
QED

Triviality irm_erase_arity:
  FST (rr_branch (irm_erase edges) tag) = FST (rr_branch edges tag)
Proof
  simp[rr_branch_def,irm_erase_lookup] >> Cases_on `ALOOKUP edges tag` >> simp[] >>
  Cases_on `x` >> simp[]
QED

Theorem irm_exposed_port:
  irm_expose (rr_signature n,v) = rr_expose n v
Proof
  Cases_on `n` >> Cases_on `v` >> simp[irm_expose_def,irm_private_signature,rr_expose_def,irm_erase_arity]
QED

Theorem irm_public_route:
  rr_route (irm_private (rr_signature n)) v msg = rr_route n v msg
Proof
  Cases_on `n` >> rename1 `RRNode name event edges` >> Cases_on `v` >> rename1 `RRView outer routes` >>
  Cases_on `msg` >> rename1 `RRMsg expect tag fields` >>
  `rr_signature (RRNode name event (irm_erase edges)) = rr_signature (RRNode name event edges)`
      by metis_tac[irm_erase_signature,irm_private_signature] >>
  simp[rr_route_def,irm_private_signature,rr_expose_def,irm_erase_arity,irm_erase_lookup] >>
  Cases_on `ALOOKUP routes tag` >> simp[] >> PairCases_on `x` >> simp[] >>
  Cases_on `ALOOKUP edges x0` >> simp[] >> PairCases_on `x` >> simp[]
QED

Triviality irm_select:
  rr_compatible width (RRNode name event edges) (RRView label routes) /\
  ALOOKUP routes k = SOME (tag,wpc) ==> IS_SOME (ALOOKUP edges tag) /\ wpc < width
Proof
  rw[rr_compatible_def] >> `MEM (k,tag,wpc) routes` by metis_tac[ALOOKUP_MEM] >>
  fs[EVERY_MEM] >> first_x_assum drule >> simp[]
QED

Theorem irm_route_bound:
  rr_compatible width n v /\ rr_route n v msg = SOME (inner,wpc) ==> wpc < width
Proof
  Cases_on `n` >> Cases_on `v` >> Cases_on `msg` >>
  simp[rr_route_def,AllCaseEqs()] >> metis_tac[irm_select]
QED

(* Check the external port, route constructor, inherited arity, and next
   addresses on both sides. A wire may repeat an inner destination. *)
Theorem irm_mapped_reply:
  rr_compatible width n v ==>
    rr_reply (rr_mapped width n v) msg =
    case rr_route n v msg of NONE => NONE | SOME (inner,nextw) =>
      OPTION_MAP (λnext. next * width + nextw) (rr_reply n inner)
Proof
  Cases_on `n` >> rename1 `RRNode name event edges` >> Cases_on `v` >> rename1 `RRView label routes` >>
  Cases_on `msg` >> rename1 `RRMsg expect tag fields` >> strip_tac >>
  `rr_signature (RRNode label event (MAP (λ(k,d). (k,rr_link width edges d)) routes)) =
   rr_expose (RRNode name event edges) (RRView label routes)`
    by metis_tac[rr_signature_mapped,rr_mapped_def] >>
  simp[rr_reply_def,rr_mapped_def,rr_route_def,ALOOKUP_MAP] >>
  Cases_on `expect = rr_expose (RRNode name event edges) (RRView label routes)` >> simp[] >>
  Cases_on `ALOOKUP routes tag` >> simp[] >> PairCases_on `x` >> simp[] >>
  `IS_SOME (ALOOKUP edges x0)` by metis_tac[irm_select] >>
  Cases_on `ALOOKUP edges x0` >> fs[] >> PairCases_on `x` >> simp[rr_link_def,rr_branch_def,rr_reply_def] >>
  rw[] >> fs[rr_reply_def,MULT_COMM]
QED

Triviality irm_port_name[simp]:
  irm_label (rr_signature n) = rr_name n
Proof Cases_on `n` >> simp[irm_label_def,rr_signature_def,rr_name_def]
QED

Triviality irm_pair_view:
  rr_mountable code wire /\ pc < LENGTH code /\ wpc < LENGTH wire ==>
  ?n row v. oEL pc code = SOME n /\ oEL wpc wire = SOME row /\
    ALOOKUP row (rr_name n) = SOME v /\ rr_compatible (LENGTH wire) n v /\
    oEL (pc * LENGTH wire + wpc) (rr_compile code wire) = SOME (rr_mapped (LENGTH wire) n v)
Proof
  strip_tac >> drule_all rr_compile_at >> strip_tac >>
  `rr_pair_ok (LENGTH wire) (EL pc code) (EL wpc wire)`
    by (fs[rr_mountable_def,EVERY_EL] >> metis_tac[]) >>
  qexistsl_tac [`EL pc code`,`EL wpc wire`] >> simp[oEL_THM] >>
  Cases_on `ALOOKUP (EL wpc wire) (rr_name (EL pc code))` >> fs[rr_pair_ok_def,rr_row_def]
QED

Theorem irm_base_layer:
  rr_valid code ==>
  irm_implements (rr_offer code) (rr_advance code) (λi. i < LENGTH code) I code
Proof
  simp[irm_implements_def] >> metis_tac[rr_advance_bound]
QED

(* A whole source process may itself consist of mounted wires. The interface
   gives the next wire exactly the same information as an external caller. *)
Theorem irm_mount_layer:
  rr_mountable code wire /\ irm_implements get adv good pack code ==>
  irm_implements (irm_wrap_get wire get) (irm_wrap_advance wire get adv)
    (λ(s,w). good s /\ w < LENGTH wire)
    (λ(s,w). pack s * LENGTH wire + w) (rr_compile code wire)
Proof
  simp[irm_implements_def,FORALL_PROD] >> strip_tac >> rpt gen_tac >> strip_tac >>
  rename1 `good s` >> rename1 `w < LENGTH wire` >>
  first_x_assum (qspec_then `s` mp_tac) >> simp[] >> strip_tac >>
  drule_all irm_pair_view >> strip_tac >>
  `get s = SOME (rr_signature n)` by fs[rr_offer_def] >>
  `irm_site wire get (s,w) = SOME (rr_signature n,v)` by simp[irm_site_def] >>
  `pack s * LENGTH wire + w < LENGTH code * LENGTH wire` by metis_tac[rr_rank_bound] >>
  qpat_x_assum `oEL (_ + _) _ = _` (fn th => assume_tac (ONCE_REWRITE_RULE [ADD_COMM] th)) >>
  conj_tac >- (pure_rewrite_tac[rr_compile_length] >> qpat_x_assum `_ + _ < _ * _` mp_tac >> decide_tac) >>
  conj_tac >- simp[irm_wrap_get_def,rr_offer_def,rr_signature_mapped,irm_exposed_port] >>
  gen_tac >> simp[rr_advance_def,irm_mapped_reply,irm_wrap_advance_def,irm_public_route] >>
  Cases_on `rr_route n v msg` >> simp[] >> PairCases_on `x` >> simp[] >>
  `x1 < LENGTH wire` by metis_tac[irm_route_bound] >>
  qpat_x_assum `!msg. rr_advance _ _ _ = _ /\ _` (qspec_then `x0` mp_tac) >>
  simp[rr_advance_def] >> strip_tac >> Cases_on `adv s x0` >> simp[] >> metis_tac[ADD_COMM]
QED
Datatype:
  irm_verdict = IRMDiscard | IRMHeld | IRMInvalid | IRMTaken
End

Definition irm_tick_def:
  irm_tick advance st (decision:num,msg) =
    if decision = 0 then (IRMDiscard,st) else
    if decision = 1 then (IRMHeld,st) else
    case advance st msg of NONE => (IRMInvalid,st) | SOME st' => (IRMTaken,st')
End

(* The graph's held delivery may advance its cursor.  State here denotes only
   the resident, which receives an answer only when the graph asks it to react. *)
Theorem irm_tick_plan:
  irm_tick advance st (iplan bound route allowed prior cursor reacts, msg) =
   if bound = SOME route /\ allowed /\
      (case prior of NONE => T | SOME n => n < cursor) then
     if reacts then
       (case advance st msg of NONE => (IRMInvalid,st) | SOME st' => (IRMTaken,st'))
     else (IRMHeld,st)
   else (IRMDiscard,st)
Proof
  rw[iplan_def,irm_tick_def] >> gvs[]
QED

Definition irm_bisim_def:
  irm_bisim get advance see step R <=>
    !u v. R u v ==>
       get u = see v /\ !msg. OPTREL R (advance u msg) (step v msg)
End

Definition irm_turn_def:
  irm_turn get advance st receipt =
    let t = irm_tick advance st receipt in
      ((receipt,get st,FST t,get (SND t)),SND t)
End

Theorem irm_tick_bisim:
  irm_bisim get advance see step R /\ R u v ==>
  FST (irm_tick advance u receipt) = FST (irm_tick step v receipt) /\
  R (SND (irm_tick advance u receipt)) (SND (irm_tick step v receipt))
Proof
  Cases_on ‘receipt’ >> rename1 ‘irm_tick advance u (decision,msg)’ >>
  rw[irm_tick_def] >> fs[irm_bisim_def] >>
  ‘OPTREL R (advance u msg) (step v msg)’ by metis_tac[] >>
  Cases_on ‘advance u msg’ >> Cases_on ‘step v msg’ >> gvs[]
QED

Theorem irm_turn_bisim:
  irm_bisim get advance see step R /\ R u v ==>
  FST (irm_turn get advance u receipt) = FST (irm_turn see step v receipt) /\
  R (SND (irm_turn get advance u receipt)) (SND (irm_turn see step v receipt))
Proof
  strip_tac >>
  drule_all irm_tick_bisim >> disch_then (qspec_then ‘receipt’ strip_assume_tac) >>
  simp[irm_turn_def] >> fs[irm_bisim_def] >> metis_tac[]
QED

(* A selector sees chronological receipts and the current offer. An ordinary
   fixed inbox tape is a list of constant selectors. *)
Definition irm_drive_def:
  irm_drive get advance st prefix [] = ([],st) /\
  irm_drive get advance st prefix (select::later) =
    let t = irm_turn get advance st (select prefix (get st));
        tail = irm_drive get advance (SND t) (prefix ++ [FST t]) later
    in (FST t :: FST tail, SND tail)
End

Triviality irm_app_cons:
  (prefix ++ [a]) ++ rest = prefix ++ a::rest
Proof Induct_on ‘prefix’ >> simp[]
QED

Theorem irm_drive_append:
  !xs st prefix ys.
  irm_drive get advance st prefix (xs ++ ys) =
    let a = irm_drive get advance st prefix xs;
        b = irm_drive get advance (SND a) (prefix ++ FST a) ys in
    (FST a ++ FST b, SND b)
Proof
  Induct >> simp[irm_drive_def] >> rpt gen_tac >>
  simp[irm_drive_def,irm_app_cons]
QED

Theorem irm_drive_bisim:
  irm_bisim get advance see step R ==>
  !selectors u v prefix. R u v ==>
   FST (irm_drive get advance u prefix selectors) =
   FST (irm_drive see step v prefix selectors) /\
   R (SND (irm_drive get advance u prefix selectors))
     (SND (irm_drive see step v prefix selectors))
Proof
  strip_tac >> Induct >> simp[irm_drive_def] >>
  rpt gen_tac >> strip_tac >>
  ‘get u = see v’ by fs[irm_bisim_def] >>
  ‘FST (irm_turn get advance u (h prefix (see v))) =
   FST (irm_turn see step v (h prefix (see v))) /\
   R (SND (irm_turn get advance u (h prefix (see v))))
     (SND (irm_turn see step v (h prefix (see v))))’ by metis_tac[irm_turn_bisim] >>
  simp[] >> metis_tac[]
QED

Definition irm_history_def:
  irm_history get advance st receipts =
    irm_drive get advance st [] (MAP (λi _ _. i) receipts)
End

Theorem irm_constant:
  !xs st a b. irm_drive get advance st a (MAP (λi _ _. i) xs) =
              irm_drive get advance st b (MAP (λi _ _. i) xs)
Proof
  Induct >> simp[irm_drive_def] >> metis_tac[]
QED

Theorem irm_history_thm:
  (irm_history get advance st [] = ([],st)) /\
  (irm_history get advance st (receipt::rest) =
     let t = irm_turn get advance st receipt;
         tail = irm_history get advance (SND t) rest in
       (FST t :: FST tail, SND tail))
Proof
  simp[irm_history_def,irm_drive_def] >> metis_tac[irm_constant]
QED

Theorem irm_history_append:
  irm_history get advance st (xs ++ ys) =
    let a = irm_history get advance st xs;
        b = irm_history get advance (SND a) ys in
    (FST a ++ FST b, SND b)
Proof
  simp[irm_history_def,MAP_APPEND,irm_drive_append] >> metis_tac[irm_constant]
QED

Theorem irm_history_bisim:
  irm_bisim get advance see step R /\ R u v ==>
  FST (irm_history get advance u receipts) = FST (irm_history see step v receipts) /\
  R (SND (irm_history get advance u receipts)) (SND (irm_history see step v receipts))
Proof
  simp[irm_history_def] >> metis_tac[irm_drive_bisim]
QED

(* Completeness. A single forced reaction observes whether the residual
   exists, and every subsequent offered suffix can inspect that residual. *)
Definition irm_equal_def:
  irm_equal get advance see step u v <=>
    get u = see v /\
    !receipts. FST (irm_history get advance u receipts) =
               FST (irm_history see step v receipts)
End

Triviality irm_force_receipt:
  irm_equal get advance see step u v ==>
  !msg rest.
  (let t = irm_tick advance u (2,msg);
       t' = irm_tick step v (2,msg) in
   FST t = FST t' /\ get (SND t) = see (SND t') /\
   FST (irm_history get advance (SND t) rest) =
   FST (irm_history see step (SND t') rest))
Proof
  rw[irm_equal_def] >>
  first_x_assum (qspec_then ‘(2,msg)::rest’ mp_tac) >>
  simp[irm_history_thm,irm_turn_def]
QED

Theorem irm_equal_bisim:
  irm_bisim get advance see step (irm_equal get advance see step)
Proof
  rw[irm_bisim_def]
  >- fs[irm_equal_def] >>
  drule irm_force_receipt >> disch_then (qspec_then ‘msg’ mp_tac) >>
  Cases_on ‘advance u msg’ >> Cases_on ‘step v msg’ >>
  simp[irm_tick_def,irm_equal_def] >> metis_tac[]
QED

Theorem irm_full_abstraction:
  irm_equal get advance see step u v <=>
  ?R. irm_bisim get advance see step R /\ R u v
Proof
  eq_tac
  >- (strip_tac >> qexists_tac ‘irm_equal get advance see step’ >>
      simp[irm_equal_bisim]) >>
  strip_tac >> rw[irm_equal_def]
  >- fs[irm_bisim_def] >>
  metis_tac[irm_history_bisim]
QED

Theorem irm_adaptive_complete:
  irm_equal get advance see step u v <=>
  get u = see v /\ !prefix selectors.
   FST (irm_drive get advance u prefix selectors) =
   FST (irm_drive see step v prefix selectors)
Proof
  eq_tac
  >- (strip_tac >> conj_tac >- fs[irm_equal_def] >>
      metis_tac[irm_drive_bisim,irm_equal_bisim]) >>
  simp[irm_equal_def,irm_history_def]
QED

Theorem irm_implements_bisim:
  irm_implements get adv good pack code ==>
    irm_bisim get adv (rr_offer code) (rr_advance code) (λs pc. good s /\ pc = pack s)
Proof
  strip_tac >> simp[irm_bisim_def] >> rpt gen_tac >> strip_tac >> gvs[] >>
  fs[irm_implements_def] >> first_x_assum drule >> simp[] >> strip_tac >>
  gen_tac >> Cases_on `adv s msg` >> simp[] >> metis_tac[]
QED

Theorem irm_implements_experiments:
  irm_implements get adv good pack code /\ good s ==>
    let src = irm_drive get adv s past selectors;
        exe = irm_drive (rr_offer code) (rr_advance code) (pack s) past selectors in
      FST src = FST exe /\ good (SND src) /\ SND exe = pack (SND src)
Proof
  strip_tac >> drule irm_implements_bisim >>
  disch_then (mp_tac o MATCH_MP irm_drive_bisim) >>
  disch_then (qspecl_then [`selectors`,`s`,`pack s`,`past`] mp_tac) >> simp[]
QED
