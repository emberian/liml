Theory clockProofChartSparse
Ancestors clockProofChart clockProofDegree circleTransportClaim arithmetic list

(* A support lists exceptional positive input magnitudes. Off the list, a
   chart is constant when the unsigned slope is zero and is a signed
   linear map of that magnitude otherwise. Over-approximating is safe:
   even a nonintegral preimage can contribute its floor. *)
Definition cps_preimages_def:
  cps_preimages s ys = if s = 0 then [] else MAP (λh. h DIV s) ys
End

Definition cps_join_def:
  cps_join (s,xs) (t,ys) = (s*t, xs ++ cps_preimages s ys)
End

Definition cps_support_def:
  cps_support (CPCLinear p) = (ct_magnitude (cpt_degree p),[]) /\
  cps_support (CPCSet z) = (0,[]) /\
  cps_support (CPCAt n yes no) =
    (let (s,xs) = cps_support no in (s,n::xs)) /\
  cps_support (CPCCompose f g) = cps_join (cps_support f) (cps_support g)
End

Definition cps_points_def:
  cps_points c = SND (cps_support c)
End
