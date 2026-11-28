Theory presentedClockStreamClients
Ancestors presentedClockStreamGuards presentedClockStreaming presentedClockObservation
          observationJointDialogue list pair

(* Both suspended methods expect the same observation interface. Their implementations
   may consult the complete public dialogue, the latest request, and the observed
   result to produce a reply or proof. A request chooses a word and a receiving site. *)
Definition psc_prefix_def:
  psc_prefix past = FLAT (MAP (λe. FST (FST e)) past)
End

Definition psc_live_def:
  psc_live old fresh f translate read method past (u,y) =
    let w = psc_prefix past ++ u in
    method past (u,y) (read (pcr_carry old fresh f w (translate w) y))
End

Definition psc_menu_def:
  psc_menu ys ns menu <=>
    !past u y. MEM (u,y) (menu past) ==> pco_legal ns u /\ MEM y ys
End

Definition psc_guard_def:
  psc_guard xs ns old ys f h read =
    pcsb_memory xs ns old (MAP (λy. (f y,h y)) ys) read
End

Theorem psc_guard_exact:
  pcr_chart xs ns old /\ (!y. MEM y ys ==> MEM (f y) xs /\ MEM (h y) xs) ==>
  (psc_guard xs ns old ys f h read <=> !y. MEM y ys ==> pcsb_indist ns old read (f y) (h y))
Proof
  strip_tac >>
  `EVERY (λ(x,z). MEM x xs /\ MEM z xs) (MAP (λy. (f y,h y)) ys)`
    by simp[EVERY_MEM,MEM_MAP,PULL_EXISTS] >>
  simp[psc_guard_def,pcsb_memory_exact,MEM_MAP,PULL_EXISTS] >> metis_tac[]
QED

Theorem psc_all_clients:
  pcr_chart ys ms fresh /\ (!w. pco_legal ns w ==> pco_legal ms (translate w)) /\
  (!y. MEM y ys ==> pcsb_indist ns old read (f y) (h y)) /\ psc_menu ys ns menu ==>
  !asks past. pco_legal ns (psc_prefix past) ==>
    ojd_play asks menu (psc_live old fresh f translate read method) finish past =
    ojd_play asks menu (psc_live old fresh h translate read method) finish past
Proof
  strip_tac >>
  `!w y. pco_legal ns w /\ MEM y ys ==>
      read (pcr_carry old fresh f w (translate w) y) =
      read (pcr_carry old fresh h w (translate w) y)`
    by (irule (iffRL (UNDISCH_ALL pcsb_comparison_exact)) ORELSE metis_tac[pcsb_comparison_exact]) >>
  Induct >- simp[ojd_play_def] >>
  rpt strip_tac >> simp[ojd_play_def] >> Cases_on `h' past` >> simp[] >>
  PairCases_on `x` >> Cases_on `MEM (x0,x1) (menu past)` >> simp[] >>
  `pco_legal ns x0 /\ MEM x1 ys` by metis_tac[psc_menu_def] >>
  `pco_legal ns (psc_prefix past ++ x0)` by fs[pco_legal_def] >>
  `psc_live old fresh f translate read method past (x0,x1) =
    psc_live old fresh h translate read method past (x0,x1)`
    by simp[psc_live_def] >>
  simp[] >> AP_TERM_TAC >> first_x_assum irule >> fs[psc_prefix_def,pco_legal_def,FLAT_APPEND]
QED

(* The converse already holds for the client that returns its observation
   and leaves the complete journal visible. A single legal request suffices
   to expose any lost distinction. *)
Theorem psc_guard_plays:
  pcr_chart xs ns old /\ (!y. MEM y ys ==> MEM (f y) xs /\ MEM (h y) xs) /\
  pcr_chart ys ms fresh /\ (!w. pco_legal ns w ==> pco_legal ms (translate w)) ==>
  (psc_guard xs ns old ys f h read <=>
   !menu asks. psc_menu ys ns menu ==>
    ojd_play asks menu (psc_live old fresh f translate read (λpast q x. x)) (K ()) [] =
    ojd_play asks menu (psc_live old fresh h translate read (λpast q x. x)) (K ()) [])
Proof
  strip_tac >> simp[psc_guard_exact] >> eq_tac
  >- (rpt strip_tac >> irule psc_all_clients >> qexistsl_tac [`ms`,`ns`,`ys`] >>
      fs[psc_prefix_def,pco_legal_def]) >>
  strip_tac >>
  `(!w y. pco_legal ns w /\ MEM y ys ==>
      read (pcr_carry old fresh f w (translate w) y) =
      read (pcr_carry old fresh h w (translate w) y)) <=>
   !y. MEM y ys ==> pcsb_indist ns old read (f y) (h y)`
    by (irule pcsb_comparison_exact >> metis_tac[]) >>
  pop_assum (fn th => pure_once_rewrite_tac[GSYM th]) >> rpt strip_tac >>
  qpat_x_assum `!menu asks. _` (qspecl_then [`K [(w,y)]`,`[K (SOME (w,y))]`] mp_tac) >>
  simp[psc_menu_def,ojd_play_def,ojd_cons_def,psc_live_def,psc_prefix_def]
QED
