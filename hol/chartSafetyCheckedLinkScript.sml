Theory chartSafetyCheckedLink
Ancestors chartSafetyCertificate chartSafetyPolicyBound chartSafetyArena list rich_list alist option arithmetic

(* The local certificate bounds the physical slot recorded in each table row.
   This permits the parallel-section law to be applied at that slot. *)
Triviality cgc_closed_slot:
  cgb_closed states charts win (ALOOKUP rows) /\ MEM s win /\
  cg_kind (EL s states) = 3 /\ ALOOKUP rows s = SOME a ==>
    a < LENGTH (cg_moves (EL s states))
Proof
  strip_tac >>
  `cgb_local win (ALOOKUP rows) s (EL s states)` by metis_tac[cgb_closed_def] >>
  qpat_x_assum `cgb_local _ _ _ _` (mp_tac o REWRITE_RULE[cgb_local_def]) >> asm_simp_tac (srw_ss()) []
QED

Triviality cgc_lookup_row:
  cg_wellformed states charts /\ cgb_closed states charts win (ALOOKUP rows) /\
  (!i a. ALOOKUP rows i = SOME a ==> MEM i win /\ cg_kind (EL i states) = 3) /\
  MEM g charts /\ MEM (CGEdge s t p) g ==>
  cgc_link rows (CGEdge s t p)
Proof
  strip_tac >>
  drule_all cg_row_permutation >> strip_tac >>
  drule_all cg_row_labels >> strip_tac >>
  `MEM (s,t) (cg_states charts)` by metis_tac[cg_states_exact] >>
  `(MEM s win <=> MEM t win) /\
   (!a. a < LENGTH p ==>
     (cgb_selected states win (ALOOKUP rows) s a <=>
      cgb_selected states win (ALOOKUP rows) t (EL a p)))`
    by metis_tac[cgb_closed_def,cgb_parallel_def] >>
  Cases_on `ALOOKUP rows s`
  >- (Cases_on `ALOOKUP rows t` >> simp[cgc_link_def] >>
      `MEM t win /\ cg_kind (EL t states) = 3` by metis_tac[] >>
      `cgb_local win (ALOOKUP rows) s (EL s states)` by metis_tac[cgb_closed_def] >>
      qpat_x_assum `cgb_local _ _ _ _` (mp_tac o REWRITE_RULE[cgb_local_def]) >> asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  rename1 `ALOOKUP rows s = SOME a` >>
  `MEM s win /\ cg_kind (EL s states) = 3` by metis_tac[] >>
  `a < LENGTH p` by metis_tac[cgc_closed_slot] >>
  `ALOOKUP rows t = SOME (EL a p)` by metis_tac[cgb_selected_def] >>
  simp[cgc_link_def,cg_nth_el]
QED

Theorem cgc_closed_link:
  cg_wellformed states charts /\ cgb_closed states charts win (ALOOKUP rows) /\
  (!s a. ALOOKUP rows s = SOME a ==> MEM s win /\ cg_kind (EL s states) = 3) /\
  MEM g charts /\ MEM row g ==> cgc_link rows row
Proof Cases_on `row` >> metis_tac[cgc_lookup_row]
QED

Theorem cgc_closed_links:
  cg_wellformed states charts /\ cgb_closed states charts win (ALOOKUP rows) /\
  (!s a. ALOOKUP rows s = SOME a ==> MEM s win /\ cg_kind (EL s states) = 3) ==>
  EVERY (cgc_link rows) (FLAT charts)
Proof simp[EVERY_MEM,MEM_FLAT] >> metis_tac[cgc_closed_link]
QED
