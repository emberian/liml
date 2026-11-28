Theory generativePortGrowthAudit
Ancestors generativePortGrowthWire generativePortGrowthFrame generativePortGrowthOrigin
          generativePortGrowth generativeFrameWire generativeFrame interactionResidentParts list

(* The full saved chart is checked independently of the smaller visible
   coordinates. Keeping the visible fields cannot conceal a changed clock
   from reopening against the original stamp. *)
Theorem gpg_stamp_exact:
  (gpg_stamp desc plan = gpg_stamp desc' plan' <=>
    desc = desc' /\ gpg_projection desc plan = gpg_projection desc' plan')
Proof
  eq_tac >> simp[gpg_stamp_def] >> strip_tac >>
  `gpg_get_chart (gpg_put_chart desc ++ gpg_projection desc plan) =
     SOME (desc,gpg_projection desc plan)` by simp[REWRITE_RULE [ird_exact_def] gpg_chart_exact] >>
  `gpg_get_chart (gpg_put_chart desc' ++ gpg_projection desc' plan') =
     SOME (desc',gpg_projection desc' plan')` by simp[REWRITE_RULE [ird_exact_def] gpg_chart_exact] >>
  metis_tac[optionTheory.SOME_11,pairTheory.PAIR_EQ]
QED

Theorem gpg_changed_clock_refused:
  desc <> source ==>
  gpg_wire (1::a::(gfw_put_rows now ++ (10::(gpg_put_chart desc ++ gfw_put_image image ++ gpg_stamp source prev)))) = [0]
Proof strip_tac >> rewrite_tac[gpg_wire_deliver,gpg_deliver_def] >>
  BasicProvers.every_case_tac >> gvs[gpg_stamp_exact]
QED

Theorem gpg_wire_current_cut:
  gpg_ready (h,inj,old,big) image = SOME (env,GFPlan key w dest act) /\
  gf_compile env k p d c = SOME (GFPlan key w dest act) /\
  gpg_ports (h,inj,old,big) = (src,dst) /\
  gpg_run NONE issued env (h,inj,old,big) (GFPlan key w dest act) = [1] ==>
  (gpg_wire (1::a::(gfw_put_rows now ++
      gpg_wire (0::(gfw_put_rows issued ++ gpg_put_chart (h,inj,old,big) ++ gfw_put_image image)))) =
    gpg_result inj big key dest act a <=>
    EVERY (gf_paid now src) env /\ MEM (dst,key,gpg_send big w) now /\
    MEM (dst,key,a) now /\ MEM (src,key,gpg_pull big a) now)
Proof metis_tac[gpg_open_at_cut,gpg_cut]
QED

Theorem gpg_public_surviving_result:
  gpg_valid h inj old big /\ gpg_origin inj big a = SOME original ==>
  gpg_result inj big key dest act a =
   [11;key;dest;a;gpg_pull big a;gf_answer act (gpg_pull big a);1;gpg_pull old original]
Proof
  strip_tac >> drule (Q.INST [`a` |-> `a`] gpg_origin_return) >> simp[gpg_result_def,LET_THM]
QED

Theorem gpg_public_fresh_result:
  gpg_valid h inj old big /\ gpg_origin inj big a = NONE ==>
  gpg_result inj big key dest act a =
   [11;key;dest;a;gpg_pull big a;gf_answer act (gpg_pull big a);0]
Proof
  strip_tac >> drule (Q.INST [`a` |-> `a`] gpg_origin_return) >> simp[gpg_result_def,LET_THM]
QED
