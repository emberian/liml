Theory chartSafetyCheckedMove
Ancestors chartSafetyCertificate chartSafetyPolicyBound chartSafetyGame chartSafetyArena
  chartSafetyFixpoint list rich_list option alist pair arithmetic

Triviality cgm_absent_move:
  ~MEM s win /\ ALOOKUP rows s = NONE ==> cgc_move win rows s q
Proof Cases_on `q` >> simp[cgc_move_def]
QED

(* The checker reads concrete menu entries. At a resident state, equivariance
   of the supplied policy ensures that its chosen slot survived the filter. *)
Theorem cgm_verify_move:
  cg_wellformed states charts /\ cgb_closed states charts win (ALOOKUP rows) /\
  s < LENGTH states /\
  (!a. ALOOKUP rows s = SOME a ==> MEM s win /\ cg_kind (EL s states) = 3) ==>
    cgc_move win rows s (cg_reduce_at states charts s)
Proof
  strip_tac >> Cases_on `MEM s win`
  >| [ALL_TAC,
      irule cgm_absent_move >> simp[] >> Cases_on `ALOOKUP rows s` >> gvs[]] >>
  fs[cgb_closed_def] >>
  `cgb_local win (ALOOKUP rows) s (EL s states)` by metis_tac[] >>
  Cases_on `EL s states` >> gvs[cgb_local_def,cg_safe_def,cg_kind_def,cg_moves_def] >>
  simp[cg_reduce_at_def,oEL_THM,cgc_move_def]
  >- (Cases_on `ALOOKUP rows s` >> gvs[])
  >- (Cases_on `ALOOKUP rows s` >> gvs[]) >>
  simp[EXISTS_MEM,EXISTS_PROD,MEM_FILTER,cg_available_mem,cs_guard_def] >>
  metis_tac[cgb_selected_stable,cgb_selected_def,cg_kind_def,cg_moves_def,cs_guard_def]
QED
