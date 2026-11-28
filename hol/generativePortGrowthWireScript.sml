Theory generativePortGrowthWire
Ancestors generativePortGrowthFrame generativePortGrowth generativeFrameWire generativeFrame
          interactionResidentParts option list pair

Definition gpg_get_chart_def:
  gpg_get_chart = ird_pair ird_word (ird_pair (ird_list ird_word)
    (ird_pair (ird_list ird_word) (ird_list ird_word)))
End
Definition gpg_put_chart_def:
  gpg_put_chart = iwr_pair iwr_word (iwr_pair (iwr_list iwr_word)
    (iwr_pair (iwr_list iwr_word) (iwr_list iwr_word)))
End
Theorem gpg_chart_exact:
  ird_exact gpg_get_chart gpg_put_chart
Proof
  simp[gpg_get_chart_def,gpg_put_chart_def] >> rpt (irule ird_pair_exact >> conj_tac) >>
  simp[ird_word_exact,ird_list_exact]
QED

Definition gpg_stamp_def:
  gpg_stamp desc plan = gpg_put_chart desc ++ gpg_projection desc plan
End
Definition gpg_offer_def:
  gpg_offer fs desc image =
    case gpg_ready desc image of NONE => [0] | SOME (env,plan) =>
      if gpg_run NONE fs env desc plan = [1] then
        10 :: (gpg_put_chart desc ++ gfw_put_image image ++ gpg_stamp desc plan)
      else [2]
End
Definition gpg_deliver_def:
  gpg_deliver a fs desc image stamp =
    case gpg_ready desc image of NONE => [0] | SOME (env,plan) =>
      if stamp = gpg_stamp desc plan then gpg_run (SOME a) fs env desc plan else [0]
End
Definition gpg_wire_def:
  gpg_wire (0::data) =
   (case gfw_get_rows data of NONE => [0] | SOME (fs,body) =>
    case gpg_get_chart body of NONE => [0] | SOME (desc,code) =>
    case gfw_get_image code of SOME (image,[]) => gpg_offer fs desc image | _ => [0]) /\
  gpg_wire (1::a::data) =
   (case gfw_get_rows data of SOME (fs,10::body) =>
     (case gpg_get_chart body of NONE => [0] | SOME (desc,code) =>
      case gfw_get_image code of SOME (image,stamp) => gpg_deliver a fs desc image stamp | NONE => [0])
     | _ => [0]) /\
  gpg_wire _ = [0]
End

Theorem gpg_wire_offer:
  gpg_wire (0::(gfw_put_rows fs ++ gpg_put_chart desc ++ gfw_put_image image)) =
  gpg_offer fs desc image
Proof
  `gfw_get_rows (gfw_put_rows fs ++ (gpg_put_chart desc ++ gfw_put_image image)) =
    SOME (fs,gpg_put_chart desc ++ gfw_put_image image)` by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gpg_get_chart (gpg_put_chart desc ++ gfw_put_image image) = SOME (desc,gfw_put_image image)`
    by simp[REWRITE_RULE [ird_exact_def] gpg_chart_exact] >>
  `gfw_get_image (gfw_put_image image) = SOME (image,[])` by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC,gpg_wire_def] >> asm_rewrite_tac[] >> simp[]
QED

Theorem gpg_wire_deliver:
  gpg_wire (1::a::(gfw_put_rows fs ++ (10::(gpg_put_chart desc ++ gfw_put_image image ++ stamp)))) =
  gpg_deliver a fs desc image stamp
Proof
  `gfw_get_rows (gfw_put_rows fs ++ (10::(gpg_put_chart desc ++ gfw_put_image image ++ stamp))) =
     SOME (fs,10::(gpg_put_chart desc ++ gfw_put_image image ++ stamp))`
    by simp[REWRITE_RULE [ird_exact_def] gfw_rows_exact] >>
  `gpg_get_chart (gpg_put_chart desc ++ (gfw_put_image image ++ stamp)) =
     SOME (desc,gfw_put_image image ++ stamp)` by simp[REWRITE_RULE [ird_exact_def] gpg_chart_exact] >>
  `gfw_get_image (gfw_put_image image ++ stamp) = SOME (image,stamp)`
    by simp[REWRITE_RULE [ird_exact_def] gfw_image_exact] >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [GSYM APPEND_ASSOC]) >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC,gpg_wire_def] >> ASM_SIMP_TAC std_ss [] >> simp[] >>
  PURE_REWRITE_TAC[GSYM APPEND_ASSOC] >> asm_rewrite_tac[] >> simp[]
QED

Theorem gpg_open_at_cut:
  gpg_ready desc image = SOME (env,plan) /\ gpg_run NONE issued env desc plan = [1] ==>
  gpg_wire (1::a::(gfw_put_rows current ++
     gpg_wire (0::(gfw_put_rows issued ++ gpg_put_chart desc ++ gfw_put_image image)))) =
     gpg_run (SOME a) current env desc plan
Proof
  strip_tac >>
  `gpg_offer issued desc image = 10::(gpg_put_chart desc ++ gfw_put_image image ++ gpg_stamp desc plan)`
    by simp[gpg_offer_def] >>
  PURE_ASM_REWRITE_TAC[gpg_wire_offer,gpg_wire_deliver] >> simp[gpg_deliver_def]
QED

(* These two archived closures agree at issuance and at the fresh reply
   but differ on an independently arriving old ticket. Compare the
   complete current-cut decisions, including the partial old origin. *)
Theorem gpg_growth_observation:
  let id = (0n,[0;1;2],[0;1;2],[0;1;2;3]);
      twist = (0n,[0;1;2],[0;2;1],[0;2;1;3]);
      image = (1n,0n,2n,0n,F,[]:bool list,[(0n,0n,7n);(1n,0n,0n)]);
      fs = [(0n,7n,0n);(0n,7n,1n);(0n,7n,2n);(0n,7n,3n)];
      issue = λd. gpg_wire (0::(gfw_put_rows fs ++ gpg_put_chart d ++ gfw_put_image image));
      deliver = λd a. gpg_wire (1::a::(gfw_put_rows fs ++ issue d))
  in
    issue id <> issue twist /\
    gpg_projection id (GFPlan 7 0 7 GFIncoming) = [0;7;0] /\
    gpg_projection twist (GFPlan 7 0 7 GFIncoming) = [0;7;0] /\
    deliver id 3 = [11;7;7;3;3;3;0] /\ deliver twist 3 = deliver id 3 /\
    deliver id 1 = [11;7;7;1;1;1;1;1] /\ deliver twist 1 = [11;7;7;1;2;2;1;2]
Proof EVAL_TAC
QED
