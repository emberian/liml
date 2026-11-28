Theory requestTransportConversion
Ancestors
  requestTransport requestTransportLaws residentConvertedTyping
  residentConvertedSubstitution residentConversion residentCalculus
  requestKeyNormal residentIndexNormal residentSubstitutionEquality arithmetic list combin

Theorem rq_natural_weaken[local]:
  cv_infer J G k = SOME RNat ==>
  cv_infer J (A::G) (rc_ren SUC k) = SOME RNat
Proof
  simp[cv_infer_exact] >> strip_tac >>
  `rc_renok (A::G) G SUC` by (rw[rc_renok_def] >> simp[]) >>
  metis_tac[cv_synth_renaming,rc_tren_def]
QED

Theorem rq_context_formed:
  cv_has J (MAP (K RNat) vs) k RNat ==> cv_wfctx J (rq_context k vs)
Proof
  simp[cv_has_def,cv_accept_def,cv_type_nat,GSYM cv_infer_exact] >> strip_tac >>
  qabbrev_tac `G = MAP (K RNat) vs` >>
  `!A. cv_infer J (A::G) (rc_ren SUC k) = SOME RNat`
    by metis_tac[rq_natural_weaken] >>
  `!A B. cv_infer J (B::A::G) (rc_ren SUC (rc_ren SUC k)) = SOME RNat`
    by metis_tac[rq_natural_weaken] >>
  `!A B C. cv_infer J (C::B::A::G) (rc_ren SUC (rc_ren SUC (rc_ren SUC k))) = SOME RNat`
    by metis_tac[rq_natural_weaken] >>
  fs[rc_ren_comp,o_DEF,Abbr`G`] >>
  simp[rq_context_def,cv_wfctx_def,cv_wft_def,cv_infer_def] >>
  rewrite_tac[DECIDE ``2 = SUC (SUC 0)``,DECIDE ``1 = SUC 0``,rc_lookup_def] >>
  simp[]
QED

Theorem rq_callback_decision:
  cv_decide fs (MAP (K RNat) vs) l RNat /\
  cv_decide fs (MAP (K RNat) vs) r RNat /\ cv_index_equal l r ==>
  (cv_decide fs (rq_context l vs) body B <=> cv_decide fs (rq_context r vs) body B)
Proof
  simp[cv_finite_profile_decision] >>
  metis_tac[rq_continuation_reindex,rq_context_formed]
QED

(* Changes of presentation of the request key preserve the *whole* machine
   result even on refusal. A conversion must first pass both formation checks. *)
Theorem rq_replace_key:
  cv_decide fs (MAP (K RNat) vs) r RNat /\
  cv_decide fs (MAP (K RNat) vs) r' RNat /\ cv_index_equal r r' ==>
  rq_run fs vs s pre post l r w a b B = rq_run fs vs s pre post l r' w a b B
Proof
  strip_tac >>
  `cv_decide fs (rq_context r vs) b B <=> cv_decide fs (rq_context r' vs) b B`
    by metis_tac[rq_callback_decision] >>
  `cv_index_equal l r <=> cv_index_equal l r'`
    by metis_tac[cv_index_equal_exact] >>
  `rc_eval (rq_env vs) r = rc_eval (rq_env vs) r'` by metis_tac[cv_index_equal_exact] >>
  simp[rq_run_def,LET_THM]
QED

Theorem rq_coordinates_present_affine_quotient:
  cv_synth J G l RNat /\ cv_synth J G r RNat ==>
  (rq_key_nf (LENGTH G) l = rq_key_nf (LENGTH G) r <=>
   ix_normalize l = ix_normalize r)
Proof
  simp[ix_normalize_exact] >> metis_tac[rq_key_nf_complete]
QED

Theorem rq_reindexed_coordinates:
  cv_synth J G l RNat /\ cv_synth J G r RNat /\
  rq_key_nf (LENGTH G) l = rq_key_nf (LENGTH G) r /\
  cv_par_equal G s d ==>
  rq_key_nf n (rc_sub s l) = rq_key_nf n (rc_sub d r)
Proof
  strip_tac >>
  `cv_index_equal l r` by metis_tac[rq_key_nf_complete] >>
  `cv_index_equal (rc_sub s l) (rc_sub d l)` by
    metis_tac[cv_equal_substitutions_reindex_term] >>
  `cv_index_equal (rc_sub d l) (rc_sub d r)` by metis_tac[cv_index_sub] >>
  fs[cv_index_equal_exact] >> simp[rq_key_nf_def,rq_coords_exact]
QED
