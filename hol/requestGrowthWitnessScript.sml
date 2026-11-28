Theory requestGrowthWitness
Ancestors
  requestGrowthSeam arithmetic
  requestTicketMove requestTransport residentCalculus residentChecker
  residentConversion residentConvertedTyping residentConvertedReduction
  residentReduction residentSubstitutionEquality requestKeyNormal list pair

Theorem rg_context_width:
  LENGTH xs = LENGTH ys ==> rq_context l xs = rq_context l ys
Proof
  strip_tac >> simp[rq_context_def] >>
  simp[LIST_EQ_REWRITE,EL_MAP]
QED

Theorem rg_seam_resume_at_width:
  rg_seam_ok fs vs l B (u,t) (v,t') /\ LENGTH values = LENGTH vs ==>
  rq_move fs values start pre (post ++ u) l r w a t B =
  rq_move fs values start pre (post ++ v) l r w a t' B
Proof
  strip_tac >> irule rg_seam_resume >>
  fs[rg_seam_ok_def,rg_body_ok_def] >>
  metis_tac[rg_context_width]
QED

Theorem rg_outside_basis[local]:
  rg_body_ok fs vs l B t /\ LENGTH (rq_context l vs) <= i ==>
    rc_eval (cv_basis i) t = rc_eval cv_zero t
Proof
  simp[rg_body_ok_def,cv_decide_exact,cv_accept_def] >> strip_tac >>
  irule cv_synth_reads_context >>
  qexistsl_tac [`B'`,`rq_context l vs`,`rc_admits fs`] >>
  simp[cv_env_agree_def,cv_basis_def,cv_zero_def] >> decide_tac
QED

(* A disagreement between two typed callback bodies has a finite witness.
   These are numerical valuations of the open source; a basis point need
   not itself be an admitted credential at this particular cut. *)
Theorem rg_body_countervaluation:
  rg_body_ok fs vs l B t /\ rg_body_ok fs vs l B u ==>
  (~cv_index_equal t u <=>
   rc_eval cv_zero t <> rc_eval cv_zero u \/
   ?i. i < LENGTH (rq_context l vs) /\ rc_eval (cv_basis i) t <> rc_eval (cv_basis i) u)
Proof
  strip_tac >> eq_tac
  >- (simp[cv_index_equal_def,EVERY_MEM] >>
      metis_tac[rg_outside_basis,arithmeticTheory.NOT_LESS])
  >> simp[cv_index_equal_exact] >> metis_tac[]
QED

Theorem rg_seam_normal_eq:
  rg_seam_ok fs vs l B u v <=>
   FST u = FST v /\ rg_body_ok fs vs l B (SND u) /\ rg_body_ok fs vs l B (SND v) /\
   rq_key_nf (LENGTH (rq_context l vs)) (SND u) = rq_key_nf (LENGTH (rq_context l vs)) (SND v)
Proof
  simp[rg_seam_ok_def,rq_key_nf_def,rq_coords_exact] >>
  metis_tac[rg_body_countervaluation]
QED
