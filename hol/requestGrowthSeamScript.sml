Theory requestGrowthSeam
Ancestors
  requestTicketMove requestTransport residentCalculus residentChecker
  residentConversion residentConvertedTyping residentConvertedReduction
  residentReduction residentSubstitutionEquality requestKeyNormal list pair

(* A branch word is relative to the suspended request. Its body has the
   original reply telescope and the common result type of this family. *)
Definition rg_body_ok_def:
  rg_body_ok fs vs l B t = cv_decide fs (rq_context l vs) t B
End

Definition rg_seam_ok_def:
  rg_seam_ok fs vs l B u v <=>
    (FST u : bool list) = FST v /\
    rg_body_ok fs vs l B (SND u) /\ rg_body_ok fs vs l B (SND v) /\
    cv_index_equal (SND u) (SND v)
End

Theorem rg_seam_observation:
  rg_seam_ok fs vs l B (route,t) (route',u) <=>
    route = route' /\ rg_body_ok fs vs l B t /\ rg_body_ok fs vs l B u /\
    !env. rc_eval env t = rc_eval env u
Proof simp[rg_seam_ok_def,cv_index_equal_exact]
QED

Theorem rg_seam_refl:
  rg_seam_ok fs vs l B v v <=> rg_body_ok fs vs l B (SND v)
Proof simp[rg_seam_ok_def,cv_index_equal_exact]
QED

Theorem rg_seam_sym:
  rg_seam_ok fs vs l B u v <=> rg_seam_ok fs vs l B v u
Proof simp[rg_seam_ok_def,cv_index_equal_exact] >> metis_tac[]
QED

Theorem rg_seam_trans:
  rg_seam_ok fs vs l B u v /\ rg_seam_ok fs vs l B v z ==>
  rg_seam_ok fs vs l B u z
Proof simp[rg_seam_ok_def,cv_index_equal_exact] >> metis_tac[]
QED

(* Both attempts see identical complete histories after the shared
   prefix. In particular, if a ticket is revoked then both attempts refuse. *)
Theorem rg_seam_resume:
  rg_seam_ok fs vs l B (u,t) (v,t') ==>
  rq_move fs vs start pre (post ++ u) l r w a t B =
  rq_move fs vs start pre (post ++ v) l r w a t' B
Proof
  simp[rg_seam_observation,rg_body_ok_def] >> strip_tac >>
  gvs[rq_move_def,LET_THM]
QED

Theorem rg_body_recheck:
  rg_body_ok old vs l B t ==>
  (rg_body_ok fresh vs l B t <=>
   rc_supported (rc_admits fresh) l /\ cv_supported_type (rc_admits fresh) B /\
   rc_supported (rc_admits fresh) t)
Proof
  simp[rg_body_ok_def] >> strip_tac >>
  drule cv_cut_recheck >> disch_then (qspec_then `fresh` mp_tac) >>
  simp[rq_context_def,rc_supported_def,cv_supported_type_def,EVERY_MAP]
QED

Theorem rg_seam_recheck:
  rg_seam_ok old vs l B u v ==>
  (rg_seam_ok fresh vs l B u v <=>
   rc_supported (rc_admits fresh) l /\ cv_supported_type (rc_admits fresh) B /\
   rc_supported (rc_admits fresh) (SND u) /\ rc_supported (rc_admits fresh) (SND v))
Proof
  simp[rg_seam_ok_def] >> metis_tac[rg_body_recheck]
QED
