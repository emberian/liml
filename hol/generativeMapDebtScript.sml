Theory generativeMapDebt
Ancestors generativeMap generativeFrameAdmission generativeFrameWire generativeFrame
          dependentFrameDemand requestTicketAction requestTransport list pair option pred_set

(* A receiver has the specialized raw image, but no offer and no reply yet.
   Its lexical home cut and the transported permission are the complete input
   to ordinary issue. Either can already have been paid at these coordinates. *)
Definition gms_required_def:
  gms_required env h path (GFPlan key w dest act) =
    gf_lexical_debts (rq_bit h) env ++ [(rq_port h path,key,rq_ticket_move path w)]
End

Definition gms_obligations_def:
  gms_obligations fs (k,p,d,c,h,path,rows) =
    case gf_scope rows [] of NONE => NONE | SOME env =>
    case gf_compile env k p d c of NONE => NONE | SOME plan =>
      SOME (df_missing fs (gms_required env h path plan))
End

Definition gms_missing_def:
  gms_missing fs im = case gms_obligations fs im of NONE => [0n]
    | SOME debts => 14 :: gfw_put_rows debts
End

Theorem gms_run_required:
  gf_run NONE fs env h path plan = [1] <=>
  df_missing fs (gms_required env h path plan) = []
Proof
  Cases_on `plan` >> simp[gf_run_def,gms_required_def,LET_THM,df_missing_empty,gf_lexical_paid,
    EVERY_MEM,SUBSET_DEF] >> rpt IF_CASES_TAC >> gvs[] >> metis_tac[]
QED

Theorem gms_obligations_at:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan ==>
  gms_obligations fs (k,p,d,c,h,path,rows) = SOME (df_missing fs (gms_required env h path plan))
Proof simp[gms_obligations_def]
QED

Theorem gms_obligations_distinct:
  !im ds. gms_obligations fs im = SOME ds ==> ALL_DISTINCT ds
Proof
  simp[FORALL_PROD,gms_obligations_def] >> rpt gen_tac >> BasicProvers.every_case_tac >>
  simp[df_missing_distinct]
QED

Theorem gms_lexical_mem:
  !env. MEM (atPort,k,w) (gf_lexical_debts home env) <=>
    atPort = home /\ ?owner. MEM (GFTicket owner k w) env
Proof
  Induct >> simp[gf_lexical_debts_def] >> Cases_on `h` >>
  simp[gf_lexical_debts_def] >> metis_tac[]
QED

Theorem gms_debt_components:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gms_obligations fs (k,p,d,c,h,path,rows) = SOME ds ==>
  (MEM (atPort,addr,ticket) ds <=>
   ~MEM (atPort,addr,ticket) fs /\
   ((atPort = rq_bit h /\ ?id. MEM (GFTicket id addr ticket) env) \/
    (atPort,addr,ticket) = (rq_port h path,key,rq_ticket_move path w)))
Proof
  simp[gms_obligations_def,gms_required_def] >> rw[] >>
  simp[df_missing_mem,gms_lexical_mem] >> metis_tac[]
QED

(* The successful bytes are exactly the ordinary issued image and stamp.
   The quoted debt is sufficient, necessary in every repair, and contains
   each fact once even when lexical slots or the remote warrant alias. *)
Theorem gms_issue_after_donation:
  gf_scope rows [] = SOME env /\ gf_compile env k p d c = SOME plan /\
  gms_obligations fs (k,p,d,c,h,path,rows) = SOME ds ==>
  gfw_issue (extra ++ fs) (k,p,d,c,h,path,rows) =
  if set ds SUBSET set extra
  then 1 :: (gfw_put_image (k,p,d,c,h,path,rows) ++ gf_stamp h path plan) else [2]
Proof
  rw[gms_obligations_def] >> simp[gfw_issue_def,gms_run_required,df_missing_least]
QED

Theorem gms_issue_iff_covers:
  !im ds. gms_obligations fs im = SOME ds ==>
  ((?offer. gfw_issue (extra ++ fs) im = 1::offer) <=> set ds SUBSET set extra)
Proof
  simp[FORALL_PROD,gms_obligations_def,gfw_issue_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> simp[gms_run_required,df_missing_least]
QED

Theorem gms_unrepairable_iff:
  !im. gms_missing fs im = [0] <=> !any. gfw_issue any im = [0]
Proof
  simp[FORALL_PROD,gms_missing_def,gms_obligations_def,gfw_issue_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> simp[]
QED

Theorem gms_quote_drains:
  !im ds. gms_obligations fs im = SOME ds ==>
    gms_obligations (extra ++ fs) im = SOME (FILTER (λf. ~MEM f extra) ds)
Proof
  simp[FORALL_PROD,gms_obligations_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> simp[df_missing_at_repair]
QED

Theorem gms_quote_cardinality:
  !im ds. gms_obligations fs im = SOME ds /\ (?offer. gfw_issue (extra ++ fs) im = 1::offer) ==>
  LENGTH ds <= LENGTH extra
Proof
  simp[FORALL_PROD,gms_obligations_def,gfw_issue_def] >> rpt gen_tac >>
  BasicProvers.every_case_tac >> simp[gms_run_required] >> metis_tac[df_minimum_cardinality]
QED

(* A numerical example checks both stages before an offer exists. Extending
   the target contributes ticket 8 at home. The extra clock swap separately
   requires permit 5 at port 1 even though the donor paid permit 4 at home. *)
Theorem gms_donor_paid_target_grows:
  let src = (1,0,2,0,F,[],[(0,0,10);(1,0,4)]);
      target = [(0,0,10);(1,0,4);(1,1,8)];
      fresh = (2,1,3,0,F,[T],target);
      paid = [(0,10,4)]
  in gms_audit paid src = [12] /\ gms_specialize [1;2] [T] target src = SOME fresh /\
     gms_missing paid fresh = [14;2;0;10;8;1;10;5] /\
     gfw_issue ((0,10,8)::paid) fresh = [2] /\ gfw_issue ((1,10,5)::paid) fresh = [2] /\
     (?offer. gfw_issue ([(0,10,8);(1,10,5)] ++ paid) fresh = 1::offer)
Proof EVAL_TAC
QED

Theorem gms_alias_charged_once:
  gms_missing [] (2,1,3,0,F,[],[(0,0,10);(1,0,4);(1,1,4)]) = [14;1;0;10;4]
Proof EVAL_TAC
QED
