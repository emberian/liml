Theory interactionResidentStack
Ancestors interactionResident interactionResidentLaws interactionResidentMount list rich_list option pair arithmetic

(* A source state is the process counter and one private counter per wire.
   Peeling and restoring one layer are partial only on the shape of the spine. *)
Definition irs_leaf_def:
  irs_leaf (p:num,qs:num list) = if qs = [] then SOME p else NONE
End

Definition irs_uncons_def:
  irs_uncons (p:num,ps:num list) =
    case ps of [] => NONE | q::qs => SOME ((p,qs),q)
End

Definition irs_cons_def:
  irs_cons ((p:num,qs:num list),q:num) = (p,q::qs)
End

Definition irs_get_via_def:
  irs_get_via unpack get state = OPTION_BIND (unpack state) get
End

Definition irs_advance_via_def:
  irs_advance_via unpack rep adv state m =
    OPTION_BIND (unpack state) (λs. OPTION_MAP rep (adv s m))
End

Definition irs_good_via_def:
  irs_good_via unpack good state <=> ?s. unpack state = SOME s /\ good s
End

Definition irs_rank_via_def:
  irs_rank_via unpack rank state =
    case unpack state of NONE => 0n | SOME s => rank s
End

Theorem irs_change_state:
  irm_implements get adv good rank code /\ (!s. good s ==> unpack (rep s) = SOME s) ==>
  irm_implements (irs_get_via unpack get) (irs_advance_via unpack rep adv)
    (irs_good_via unpack good) (irs_rank_via unpack rank) code
Proof
  rewrite_tac[irm_implements_def] >> strip_tac >> gen_tac >>
  pure_rewrite_tac[irs_good_via_def] >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  qpat_x_assum `!s. good s ==> rank s < _ /\ _` (qspec_then `u` mp_tac) >>
  simp[irs_get_via_def,irs_advance_via_def,irs_rank_via_def,irs_good_via_def] >>
  strip_tac >> gen_tac >>
  first_x_assum (qspec_then `msg` strip_assume_tac) >>
  Cases_on `adv u msg` >> gvs[] >> simp[irs_rank_via_def]
QED

(* The recursive representation is outside-in. The public functions below
   reverse the inside-first installation order and private-counter order once. *)
Definition irs_get_def:
  irs_get code [] = irs_get_via irs_leaf (rr_offer code) /\
  irs_get code (w::ws) = irs_get_via irs_uncons (irm_wrap_get w (irs_get code ws))
End

Definition irs_advance_def:
  irs_advance code [] = irs_advance_via irs_leaf (λp. (p,[])) (rr_advance code) /\
  irs_advance code (w::ws) = irs_advance_via irs_uncons irs_cons
    (irm_wrap_advance w (irs_get code ws) (irs_advance code ws))
End

Definition irs_good_def:
  irs_good n [] = irs_good_via irs_leaf (λp. p < n) /\
  irs_good n (w::ws) = irs_good_via irs_uncons
    (λ(s,q). irs_good n ws s /\ q < LENGTH w)
End

Definition irs_rank_def:
  irs_rank [] = irs_rank_via irs_leaf I /\
  irs_rank (w::ws) = irs_rank_via irs_uncons
    (λ(s,q). irs_rank ws s * LENGTH w + q)
End

Theorem irs_leaf_rep[simp]:
  irs_leaf (q,[]) = SOME q
Proof
  simp[irs_leaf_def]
QED

Theorem irs_uncons_rep[simp]:
  irs_uncons (irs_cons s) = SOME s
Proof
  Cases_on `s` >> Cases_on `q` >> simp[irs_uncons_def,irs_cons_def]
QED

Theorem irs_valid_source:
  rr_install code ws = SOME dest ==> rr_valid code
Proof
  Cases_on `ws` >> simp[rr_install_def,rr_mount_def,rr_mountable_def] >>
  rpt IF_CASES_TAC >> gvs[]
QED

Theorem irs_install_append:
  rr_install code (xs ++ ys) = OPTION_BIND (rr_install code xs) (λr. rr_install r ys)
Proof
  qid_spec_tac `code` >> Induct_on `xs` >> simp[rr_install_def] >-
   (rw[] >> Cases_on `rr_install code ys` >> simp[] >> metis_tac[irs_valid_source]) >>
  rpt gen_tac >> Cases_on `rr_mount code h` >> simp[]
QED

Theorem irs_install_last:
  rr_install code (REVERSE (w::ws)) = SOME dest ==>
  ?inner. rr_install code (REVERSE ws) = SOME inner /\
          rr_mountable inner w /\ dest = rr_compile inner w
Proof
  simp[REVERSE_DEF,irs_install_append] >>
  Cases_on `rr_install code (REVERSE ws)` >> simp[rr_install_def,rr_mount_def] >>
  rpt IF_CASES_TAC >> gvs[]
QED

Theorem irs_stack_induct:
  !ws code dest. rr_install code (REVERSE ws) = SOME dest ==>
    irm_implements (irs_get code ws) (irs_advance code ws)
      (irs_good (LENGTH code) ws) (irs_rank ws) dest
Proof
  Induct >> rpt gen_tac >> strip_tac >-
   (gvs[rr_install_def, AllCaseEqs()] >>
    simp[irs_get_def,irs_advance_def,irs_good_def,irs_rank_def] >>
    irule irs_change_state >> simp[irm_base_layer]) >>
  drule irs_install_last >> strip_tac >> pop_assum SUBST1_TAC >>
  pure_rewrite_tac[irs_get_def,irs_advance_def,irs_good_def,irs_rank_def] >>
  irule irs_change_state >> conj_tac >- simp[] >> irule irm_mount_layer >> simp[]
QED

Theorem irs_good_coords:
  !ws p ps. irs_good n ws (p,ps) <=>
            p < n /\ LIST_REL (λw q. q < LENGTH w) ws ps
Proof
  Induct >> Cases_on `ps` >> simp[irs_good_def,irs_leaf_def,irs_uncons_def,
                                    irs_good_via_def] >> metis_tac[]
QED

Definition irs_flip_def:
  irs_flip (p:num,qs:num list) = (p,REVERSE qs)
End

Theorem irs_flip_id[simp]:
  irs_flip (irs_flip s) = s
Proof
  Cases_on `s` >> simp[irs_flip_def]
QED

Definition irs_offer_def:
  irs_offer code wires = irs_get_via (SOME o irs_flip) (irs_get code (REVERSE wires))
End

Definition irs_send_def:
  irs_send code wires = irs_advance_via (SOME o irs_flip) irs_flip (irs_advance code (REVERSE wires))
End

Definition irs_fits_def:
  irs_fits n wires (p,privatePCs) <=>
     p < n /\ LIST_REL (λwire pc. pc < LENGTH wire) wires privatePCs
End

Definition irs_address_def:
  irs_address wires = irs_rank_via (SOME o irs_flip) (irs_rank (REVERSE wires))
End

Theorem irs_fits_reversed:
  irs_good_via (SOME o irs_flip) (irs_good n (REVERSE ws)) = irs_fits n ws
Proof
  simp[FUN_EQ_THM,FORALL_PROD,irs_good_via_def,irs_fits_def,irs_flip_def,irs_good_coords,
       rich_listTheory.LIST_REL_REVERSE_EQ]
QED

Theorem irs_public_semantics:
  irm_implements (irs_get code (REVERSE wires)) (irs_advance code (REVERSE wires))
    (irs_good (LENGTH code) (REVERSE wires)) (irs_rank (REVERSE wires)) dest ==>
  irm_implements (irs_offer code wires) (irs_send code wires)
    (irs_fits (LENGTH code) wires) (irs_address wires) dest
Proof
  pure_rewrite_tac[irs_offer_def,irs_send_def,GSYM irs_fits_reversed,irs_address_def] >>
  strip_tac >> irule irs_change_state >> simp[]
QED

(* Recover private source controls by Euclidean division, without executing
   or peeking into the compiled resident. Radices are the wire widths. *)
Definition irs_decode_def:
  irs_decode [] k = (k,[]) /\
  irs_decode (w::ws) k = irs_cons
     (irs_decode ws (k DIV LENGTH w), k MOD LENGTH w)
End

Definition irs_size_def:
  irs_size n [] = n /\
  irs_size n (w::ws) = irs_size n ws * LENGTH w
End

Theorem irs_digit_div:
  d < width ==> (d + width * r) DIV width = r
Proof
  metis_tac[arithmeticTheory.DIV_MULT,arithmeticTheory.ADD_COMM,arithmeticTheory.MULT_COMM]
QED

Theorem irs_decode_rank:
  !ws p qs. irs_good n ws (p,qs) ==>
     irs_decode ws (irs_rank ws (p,qs)) = (p,qs)
Proof
  Induct >> Cases_on `qs` >> simp[irs_good_coords] >>
  pure_rewrite_tac[irs_rank_def,irs_rank_via_def,irs_leaf_def,irs_uncons_def,
                   irs_decode_def,irs_cons_def] >>
  rw[] >> simp[irs_digit_div,arithmeticTheory.DIV_MULT,arithmeticTheory.MOD_MULT,irs_cons_def,
               GSYM irs_good_coords] >>
  first_x_assum (qspecl_then [`p`,`t`] mp_tac) >> simp[irs_good_coords] >>
  disch_tac >> simp[irs_cons_def]
QED

Theorem irs_rank_decode:
  !ws k. k < irs_size n ws ==>
    irs_good n ws (irs_decode ws k) /\ irs_rank ws (irs_decode ws k) = k
Proof
  Induct >> simp[irs_decode_def,irs_size_def,irs_good_coords,irs_rank_def,
                 irs_rank_via_def,irs_leaf_def] >>
  rpt gen_tac >> strip_tac >>
  `0 < LENGTH h` by (Cases_on `h` >> gvs[]) >>
  `k DIV LENGTH h < irs_size n ws` by simp[arithmeticTheory.DIV_LT_X] >>
  first_x_assum (qspec_then `k DIV LENGTH h` mp_tac) >> simp[] >> strip_tac >>
  simp[Once irs_good_def,Once irs_rank_def,irs_uncons_rep,irs_good_via_def,irs_rank_via_def] >>
  metis_tac[arithmeticTheory.DIVISION,arithmeticTheory.MULT_COMM,arithmeticTheory.ADD_COMM]
QED

Definition irs_unpack_def:
  irs_unpack wires pc = irs_flip (irs_decode (REVERSE wires) pc)
End

Theorem irs_recover:
  irs_fits n ws state ==> irs_unpack ws (irs_address ws state) = state
Proof
  Cases_on `state` >>
  simp[irs_address_def,irs_rank_via_def,irs_unpack_def,irs_flip_def,irs_fits_def] >>
  strip_tac >>
  `irs_good n (REVERSE ws) (q, REVERSE r)` by
    simp[irs_good_coords,rich_listTheory.LIST_REL_REVERSE_EQ] >>
  drule irs_decode_rank >> simp[irs_flip_def]
QED

Theorem irs_address_unique:
  irs_fits n ws s /\ irs_fits n ws t ==>
  (irs_address ws s = irs_address ws t <=> s = t)
Proof
  metis_tac[irs_recover]
QED

Theorem irs_decode_all:
  k < irs_size n (REVERSE ws) ==>
  irs_fits n ws (irs_unpack ws k) /\ irs_address ws (irs_unpack ws k) = k
Proof
  strip_tac >> drule irs_rank_decode >> strip_tac >>
  gvs[irs_unpack_def,irs_address_def,irs_rank_via_def] >>
  Cases_on `irs_decode (REVERSE ws) k` >>
  gvs[irs_good_coords,irs_flip_def,irs_fits_def,rich_listTheory.LIST_REL_REVERSE1]
QED
Theorem irs_install_size:
  !ws code dest. rr_install code (REVERSE ws) = SOME dest ==>
                 LENGTH dest = irs_size (LENGTH code) ws
Proof
  Induct >> rpt gen_tac >> strip_tac >-
   gvs[rr_install_def,AllCaseEqs(),irs_size_def] >>
  drule irs_install_last >> strip_tac >> gvs[rr_compile_length,irs_size_def]
QED

Theorem irs_widths:
  !ws code dest. rr_install code ws = SOME dest ==> EVERY (λw. 0 < LENGTH w) ws
Proof
  Induct >> simp[rr_install_def,rr_mount_def,rr_mountable_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `h` >> gvs[] >> metis_tac[]
QED

Triviality irs_zero_coordinates:
  !ws. LIST_REL (λw q. q < LENGTH w) ws (MAP (K 0) ws) <=>
       EVERY (λw. 0 < LENGTH w) ws
Proof
  Induct >> simp[]
QED

Theorem irs_fresh_fits:
  rr_install code ws = SOME dest ==>
  (irs_fits (LENGTH code) ws (p, MAP (K 0) ws) <=> p < LENGTH code)
Proof
  strip_tac >> drule irs_widths >> simp[irs_fits_def,irs_zero_coordinates]
QED

Theorem irs_rank_append:
  !outer os. LENGTH outer = LENGTH os ==>
    !inner ps p. irs_rank (outer ++ inner) (p,os ++ ps) =
                 irs_rank outer (irs_rank inner (p,ps),os)
Proof
  Induct >> Cases_on `os` >> simp[irs_rank_def,irs_uncons_def,irs_leaf_def,irs_rank_via_def]
QED

Theorem irs_address_append:
  LENGTH ys = LENGTH ysPCs ==>
  irs_address (xs ++ ys) (p,xsPCs ++ ysPCs) =
  irs_address ys (irs_address xs (p,xsPCs),ysPCs)
Proof
  simp[irs_address_def,irs_flip_def,irs_rank_via_def,REVERSE_APPEND,irs_rank_append]
QED

Theorem irs_compiled_coordinates:
  rr_install code ws = SOME dest /\ k < LENGTH dest ==>
  irs_fits (LENGTH code) ws (irs_unpack ws k) /\ irs_address ws (irs_unpack ws k) = k
Proof
  strip_tac >>
  qspecl_then [`REVERSE ws`,`code`,`dest`] mp_tac irs_install_size >>
  simp[] >> strip_tac >> irule irs_decode_all >> gvs[]
QED

Theorem irs_sim_backward:
  irm_implements (irs_offer code wires) (irs_send code wires)
     (irs_fits (LENGTH code) wires) (irs_address wires) dest /\
  rr_install code wires = SOME dest /\ pc < LENGTH dest ==>
  irs_offer code wires (irs_unpack wires pc) = rr_offer dest pc /\
  !msg. irs_send code wires (irs_unpack wires pc) msg =
     OPTION_MAP (irs_unpack wires) (rr_advance dest pc msg)
Proof
  simp[irm_implements_def] >> strip_tac >> drule_all irs_compiled_coordinates >>
  strip_tac >>
  first_x_assum (qspec_then `irs_unpack wires pc` mp_tac) >>
  simp[] >> strip_tac >> gen_tac >>
  first_x_assum (qspec_then `msg` strip_assume_tac) >>
  Cases_on `irs_send code wires (irs_unpack wires pc) msg` >> gvs[] >>
  metis_tac[irs_recover]
QED

Theorem irs_installed:
  rr_install code wires = SOME dest ==>
  irm_implements (irs_offer code wires) (irs_send code wires)
    (irs_fits (LENGTH code) wires) (irs_address wires) dest
Proof
  strip_tac >> irule irs_public_semantics >> irule irs_stack_induct >> simp[]
QED

Theorem irs_at_address:
  rr_install code wires = SOME dest /\ pc < LENGTH dest ==>
  irs_offer code wires (irs_unpack wires pc) = rr_offer dest pc /\
  !msg. irs_send code wires (irs_unpack wires pc) msg =
     OPTION_MAP (irs_unpack wires) (rr_advance dest pc msg)
Proof
  metis_tac[irs_installed,irs_sim_backward]
QED

(* The selector can choose both its envelope status and its next typed input
   after observing the entire preceding transcript. Decoding the final flat
   PC recovers every owner's private counter, including after a held input. *)
Theorem irs_experiment:
  rr_install code ws = SOME dest /\ irs_fits (LENGTH code) ws s ==>
  let source = irm_drive (irs_offer code ws) (irs_send code ws) s past selectors;
      flat = irm_drive (rr_offer dest) (rr_advance dest) (irs_address ws s) past selectors in
    FST source = FST flat /\ irs_fits (LENGTH code) ws (SND source) /\
    SND flat = irs_address ws (SND source) /\ irs_unpack ws (SND flat) = SND source
Proof
  strip_tac >> drule irs_installed >> strip_tac >> drule_all irm_implements_experiments >>
  disch_then (qspecl_then [`selectors`,`past`] mp_tac) >> simp[] >> metis_tac[irs_recover]
QED

Theorem irs_receipts:
  rr_install code ws = SOME dest /\ irs_fits (LENGTH code) ws s ==>
  let source = irm_history (irs_offer code ws) (irs_send code ws) s receipts;
      flat = irm_history (rr_offer dest) (rr_advance dest) (irs_address ws s) receipts in
    FST source = FST flat /\ irs_unpack ws (SND flat) = SND source
Proof
  simp[irm_history_def] >> metis_tac[irs_experiment]
QED

(* For two independent source networks, compilation preserves and reflects
   observational equivalence. A failed comparison means a finite witness
   including a differing offer or verdict at a particular prefix. *)
Theorem irs_observational_equivalence:
  rr_install a xs = SOME l /\ irs_fits (LENGTH a) xs s /\
  rr_install b ys = SOME r /\ irs_fits (LENGTH b) ys t ==>
  (irm_equal (irs_offer a xs) (irs_send a xs) (irs_offer b ys) (irs_send b ys) s t <=>
   irm_equal (rr_offer l) (rr_advance l) (rr_offer r) (rr_advance r)
             (irs_address xs s) (irs_address ys t))
Proof
  strip_tac >> simp[irm_equal_def] >>
  `irs_offer a xs s = rr_offer l (irs_address xs s) /\
   irs_offer b ys t = rr_offer r (irs_address ys t)` by metis_tac[irs_installed,irm_implements_def] >>
  simp[] >> metis_tac[irs_receipts]
QED
