Theory chartSafetyCertificate
Ancestors chartSafetyGame chartSafetyRegion chartSafetyFixpoint chartSafetyArena list rich_list pair option arithmetic alist pred_set

Definition cgc_move_def:
  (cgc_move win policy s (CSAct moves) <=>
    (if MEM s win then
      case ALOOKUP policy s of NONE => F | SOME chosen =>
        EXISTS (λ(a,xs). a = chosen /\ cs_guard win xs) moves
     else IS_NONE (ALOOKUP policy s)))
  /\ (cgc_move win policy s CSLoss <=> IS_NONE (ALOOKUP policy s))
  /\ (cgc_move win policy s CSGoal <=> IS_NONE (ALOOKUP policy s))
  /\ (cgc_move win policy s (CSEnv xs) <=> IS_NONE (ALOOKUP policy s))
End
Definition cgc_link_def:
  cgc_link policy (CGEdge s t perm) <=>
    case (ALOOKUP policy s, ALOOKUP policy t) of
      (NONE,NONE) => T
    | (SOME a,SOME b) => a < LENGTH perm /\ cg_nth 0 perm a = b
    | _ => F
End
Definition cgc_verify_def:
  cgc_verify states charts win policy ranks <=>
    cg_wellformed states charts /\
    let arena = cg_reduce states charts in
    cgc_region arena win ranks /\ ALL_DISTINCT (MAP FST policy) /\
    EVERY (λe. FST e < LENGTH arena) policy /\
    EVERY (λs. cgc_move win policy s (cg_nth CSLoss arena s)) (COUNT_LIST (LENGTH arena)) /\
    EVERY (cgc_link policy) (FLAT charts)
End

Theorem cgc_verify_region:
  cgc_verify states charts win policy ranks ==>
    (MEM s win <=> MEM s (cs_solve (cg_reduce states charts)))
Proof simp[cgc_verify_def] >> metis_tac[cgc_region_exact]
QED

Theorem cgc_verify_resident_move:
  cgc_verify states charts win policy ranks /\ MEM s win /\
  s < LENGTH states /\ cg_reduce_at states charts s = CSAct moves ==>
  ?a xs. ALOOKUP policy s = SOME a /\ MEM (a,xs) moves /\ cs_guard win xs
Proof
  simp[cgc_verify_def,EVERY_MEM,MEM_COUNT_LIST] >> rpt strip_tac >>
  `cgc_move win policy s (CSAct moves)` by metis_tac[cg_nth_el,cg_reduce_el,cg_reduce_length] >>
  fs[cgc_move_def] >> Cases_on `ALOOKUP policy s` >> fs[EXISTS_MEM,EXISTS_PROD] >> metis_tac[]
QED

Theorem cgc_verify_generated_edge:
  cgc_verify states charts win policy ranks /\ MEM g charts /\ MEM (CGEdge s t p) g /\
  ALOOKUP policy s = SOME a ==>
  a < LENGTH p /\ ALOOKUP policy t = SOME (EL a p)
Proof
  simp[cgc_verify_def,EVERY_MEM,MEM_FLAT] >> rpt strip_tac >>
  `cgc_link policy (CGEdge s t p)` by metis_tac[] >> fs[cgc_link_def] >>
  Cases_on `ALOOKUP policy t` >> gvs[cg_nth_el]
QED
