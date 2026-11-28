Theory interactionFoliationReceipt
Ancestors interactionFoliationExecution interactionFoliationMachine interactionFoliationProbe
          interactionResidentAdequacy interactionResidentWords interactionResidentParts
          interactionResident list pair option

(* A read-only experiment at an anchored control. It reads a full native
   successor offer, or observes the refused input that leaves the cut alone. *)
Definition ifb_read_def:
  (ifb_read name v [] = SOME F) /\
  (ifb_read name v [status] = NONE) /\
  (ifb_read name v (status::pc::words) =
     if status <> 1 then NONE else
     case ird_port words of
       SOME (RRPort label mode portarms,[]) =>
         if label = name /\ mode then SOME (~MEM (v,0n) portarms) else NONE
     | _ => NONE)
End

Triviality ifb_port_decode:
  ird_port (iwr_port p) = SOME (p,[])
Proof simp[REWRITE_RULE[ird_exact_def] ird_port_exact]
QED

Triviality ifb_read_later:
  ifb_read name v (1::pc::iwr_port (ifm_port name later)) = SOME (~MEM v later)
Proof simp[ifb_read_def,ifb_port_decode,ifm_port_def,MEM_MAP] >> metis_tac[]
QED

Definition ifb_check_def:
  ifb_check code pc name live allow a v b <=>
    MEM (pc,RRMsg (ifm_port name live) a []) allow /\ MEM v live /\
    ?out. ira_call (3::pc::(iwr_code code ++ iwr_msg (RRMsg (ifm_port name live) a []))) out /\
          ifb_read name v out = SOME b
End

Theorem ifb_current_cut:
  ifm_closed g index states /\ MEM live states ==>
  (ifb_check (ifm_code g name index states) (index live) name live allow a v b <=>
    MEM (index live,RRMsg (ifm_port name live) a []) allow /\ MEM v live /\
    (b <=> MEM a live /\ g a = g v))
Proof
  strip_tac >> Cases_on `MEM a live` >>
  simp[ifb_check_def,ife_run,ifm_send_def,ifb_read_def,ifb_read_later,ifm_after_def,MEM_FILTER] >>
  metis_tac[]
QED
