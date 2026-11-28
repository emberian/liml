Theory clockProofChart
Ancestors clockProofDegree circleTransport circleTransportClaim integer

Datatype:
  cpc_chart = CPCLinear cpt_program | CPCSet ct_int
            | CPCAt num cpc_chart cpc_chart | CPCCompose cpc_chart cpc_chart
End

Definition cpc_set_def:
  cpc_set s (CPos n) = (if n = 0 then CPos 0 else s) /\
  cpc_set s (CNeg n) = ct_neg s
End

Definition cpc_apply_def:
  cpc_apply (CPCLinear p) k = cpt_apply p k /\
  cpc_apply (CPCSet s) k = cpc_set s k /\
  cpc_apply (CPCAt n yes no) k =
    (if ct_magnitude k = n then cpc_apply yes k else cpc_apply no k) /\
  cpc_apply (CPCCompose f g) k = cpc_apply g (cpc_apply f k)
End
