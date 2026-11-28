Theory generativePortGrowthFrame
Ancestors generativePortGrowth generativeFrameAdmission generativeFrame chartSafetyArena
          list indexedLists option pair arithmetic

(* Reinterpret ticket-valued lexical declarations, including captured
   constants. Name ordinals, numeric keys, and callback syntax persist. *)
Definition gpg_slot_def:
  gpg_slot f (GFName id k) = GFName id k /\
  gpg_slot f (GFTicket id k t) = GFTicket id k (f t)
End
Definition gpg_action_def:
  gpg_action f GFIncoming = GFIncoming /\
  gpg_action f (GFCaptured t) = GFCaptured (f t)
End
Definition gpg_plan_def:
  gpg_plan f (GFPlan k w d act) = GFPlan k (f w) d (gpg_action f act)
End

Theorem gpg_at:
  !env i. gf_at (MAP (gpg_slot f) env) i = OPTION_MAP (gpg_slot f) (gf_at env i)
Proof Induct >> simp[gf_at_def] >> gen_tac >> Cases >> simp[gf_at_def]
QED
Theorem gpg_select:
  gf_select (MAP (gpg_slot f) env) k p =
  OPTION_MAP (λ(id,addr,t). (id,addr,f t)) (gf_select env k p)
Proof
  simp[gf_select_def,gpg_at] >> Cases_on `gf_at env k` >> simp[] >>
  Cases_on `x` >> simp[gpg_slot_def] >> Cases_on `gf_at env p` >> simp[] >>
  Cases_on `x` >> simp[gpg_slot_def] >> rw[]
QED
Theorem gpg_compilation:
  gf_compile (MAP (gpg_slot f) env) k p d c =
  OPTION_MAP (gpg_plan f) (gf_compile env k p d c)
Proof
  Cases_on `d` >> Cases_on `c` >> simp[gf_compile_def,gpg_select,gpg_at] >>
  BasicProvers.every_case_tac >> gvs[gpg_slot_def,gpg_action_def,gpg_plan_def]
QED
Theorem gpg_callback_natural:
  gf_answer (gpg_action f act) (f t) = f (gf_answer act t)
Proof Cases_on `act` >> simp[gpg_action_def,gf_answer_def]
QED

Definition gpg_ready_def:
  gpg_ready (h,inj,old,big) (k,p,d,c,(placeholder:bool),binary,rows) =
   if placeholder \/ ~NULL (binary:bool list) \/ ~gpg_valid h inj old big then NONE else
   case gf_scope rows [] of NONE => NONE | SOME env =>
   let grown = MAP (gpg_slot (gpg_embed inj big)) env in
   case gf_compile grown k p d c of NONE => NONE | SOME plan => SOME (grown,plan)
End

Theorem gpg_ready_compiled:
  gpg_valid h inj old big /\ gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan ==>
  gpg_ready (h,inj,old,big) (k,p,d,c,F,[],rows) =
    SOME (MAP (gpg_slot (gpg_embed inj big)) env,gpg_plan (gpg_embed inj big) plan)
Proof simp[gpg_ready_def,LET_THM,gpg_compilation]
QED

Definition gpg_ports_def:
  gpg_ports (home,inj,(old:num list),big) =
    let src = cg_nth 0 inj home in (src,cg_nth 0 big src)
End
Definition gpg_projection_def:
  gpg_projection desc (GFPlan k w d act) =
    let (_,dst) = gpg_ports desc; (_,_,_,big) = desc in [dst;k;gpg_send big w]
End
Definition gpg_result_def:
  gpg_result inj big k d act arriving =
    let back = gpg_pull big arriving; out = gf_answer act back in
      [11;k;d;arriving;back;out] ++
      case gpg_origin inj big back of NONE => [0] | SOME t => [1;t]
End
Definition gpg_run_def:
  gpg_run arrival fs env (h,inj,old,big) (GFPlan k w d act) =
    let (src,dst) = gpg_ports (h,inj,old,big) in
    if ~EVERY (gf_paid fs src) env \/ ~MEM (dst,k,gpg_send big w) fs then [2] else
    case arrival of NONE => [1] | SOME a =>
      let back = gpg_pull big a in
      if MEM (dst,k,a) fs /\ MEM (src,k,back) fs /\ MEM (src,d,gf_answer act back) fs
      then gpg_result inj big k d act a else [2]
End

(* Arbitrary independent arrivals can be in the new part of the home
   chart. The callback still has its lexical evidence after reopening. *)
Theorem gpg_cut:
  gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gpg_ports (h,inj,old,big) = (src,dst) ==>
  (gpg_run (SOME a) fs env (h,inj,old,big) (GFPlan key w dest act) =
   gpg_result inj big key dest act a <=>
   EVERY (gf_paid fs src) env /\ MEM (dst,key,gpg_send big w) fs /\
   MEM (dst,key,a) fs /\ MEM (src,key,gpg_pull big a) fs)
Proof
  strip_tac >>
  `EVERY (gf_paid fs src) env /\ MEM (src,key,gpg_pull big a) fs ==>
   MEM (src,dest,gf_answer act (gpg_pull big a)) fs` by metis_tac[gf_output_already_paid] >>
  simp[gpg_run_def,LET_THM] >>
  rpt IF_CASES_TAC >> gvs[gpg_result_def,LET_THM,EVERY_MEM,EXISTS_MEM,combinTheory.o_DEF] >> metis_tac[]
QED
