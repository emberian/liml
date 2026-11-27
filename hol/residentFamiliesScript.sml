Theory residentFamilies
Ancestors
  option pair pred_set

(* A context is the admissible environments of a HOL carrier. A type in a
   context assigns a set of admissible values to each environment. Carriers
   may differ between types, including between a function and its argument. *)
Definition fam_mor_def:
  fam_mor G D s <=> !r. G r ==> D (s r)
End

Definition fam_section_def:
  fam_section G A t <=> !r. G r ==> A r (t r)
End

Definition fam_reindex_def:
  fam_reindex s A r = A (s r)
End

Definition fam_ctx_ext_def:
  fam_ctx_ext G A p <=> G (FST p) /\ A (FST p) (SND p)
End

Definition fam_pair_sub_def:
  fam_pair_sub s t r = (s r,t r)
End

Definition fam_lift_def:
  fam_lift s p = (s (FST p),SND p)
End

Theorem fam_sub_category:
  fam_mor G G I /\
  (fam_mor G D s /\ fam_mor D E t ==> fam_mor G E (t o s))
Proof
  simp[fam_mor_def]
QED

Theorem fam_reindex_identity:
  fam_reindex I A = A
Proof
  simp[FUN_EQ_THM,fam_reindex_def]
QED

Theorem fam_reindex_compose:
  fam_reindex s (fam_reindex t A) = fam_reindex (t o s) A
Proof
  simp[FUN_EQ_THM,fam_reindex_def]
QED

Theorem fam_section_substitution:
  fam_mor G D s /\ fam_section D A t ==> fam_section G (fam_reindex s A) (t o s)
Proof
  simp[fam_mor_def,fam_section_def,fam_reindex_def]
QED

Theorem fam_comprehension:
  fam_mor G (fam_ctx_ext D A) (fam_pair_sub s t) <=>
  fam_mor G D s /\ fam_section G (fam_reindex s A) t
Proof
  simp[fam_mor_def,fam_ctx_ext_def,fam_pair_sub_def,fam_section_def,fam_reindex_def] >>
  metis_tac[]
QED

Theorem fam_comprehension_unique:
  FST o fam_pair_sub s t = s /\ SND o fam_pair_sub s t = t /\
  (!q. FST o q = s /\ SND o q = t ==> q = fam_pair_sub s t)
Proof
  simp[FUN_EQ_THM,fam_pair_sub_def] >> metis_tac[PAIR]
QED

Theorem fam_generic_var:
  fam_mor (fam_ctx_ext G A) G FST /\
  fam_section (fam_ctx_ext G A) (fam_reindex FST A) SND
Proof
  simp[fam_mor_def,fam_ctx_ext_def,fam_section_def,fam_reindex_def]
QED

Theorem fam_binder_lift:
  fam_mor G D s ==>
  fam_mor (fam_ctx_ext G (fam_reindex s A)) (fam_ctx_ext D A) (fam_lift s)
Proof
  simp[fam_mor_def,fam_ctx_ext_def,fam_lift_def,fam_reindex_def]
QED

Theorem fam_lift_composes:
  fam_lift I = I /\ fam_lift (s o t) = fam_lift s o fam_lift t
Proof
  simp[FUN_EQ_THM,FORALL_PROD,fam_lift_def]
QED

Definition fam_sigma_def:
  fam_sigma A B r p <=> A r (FST p) /\ B (r,FST p) (SND p)
End

Theorem fam_sigma_pair:
  fam_section G (fam_sigma A B) t <=>
  fam_section G A (FST o t) /\
  fam_section G (fam_reindex (fam_pair_sub I (FST o t)) B) (SND o t)
Proof
  simp[fam_section_def,fam_reindex_def,fam_pair_sub_def,fam_sigma_def] >>
  metis_tac[]
QED

Definition fam_split_def:
  fam_split body r p = body ((r,FST p),SND p)
End

Theorem fam_sigma_elimination:
  fam_section (fam_ctx_ext (fam_ctx_ext G A) B)
    (fam_reindex (λ((r,x),y). (r,(x,y))) C) body ==>
  fam_section (fam_ctx_ext G (fam_sigma A B)) C
    (λ(r,p). fam_split body r p)
Proof
  simp[fam_section_def,fam_ctx_ext_def,fam_sigma_def,fam_reindex_def,
       FORALL_PROD,fam_split_def,UNCURRY] >> metis_tac[]
QED

Theorem fam_sigma_beta_eta:
  fam_split body r (x,y) = body ((r,x),y) /\ (FST p,SND p) = p
Proof
  simp[fam_split_def]
QED

Theorem fam_sigma_base_change:
  fam_reindex s (fam_sigma A B) =
  fam_sigma (fam_reindex s A) (fam_reindex (fam_lift s) B)
Proof
  simp[FUN_EQ_THM,fam_reindex_def,fam_lift_def,fam_sigma_def]
QED

(* An actual value of Π has precisely the named fiber as its domain.
   Extensional equality therefore has no junk behavior on rejected inputs. *)
Definition fam_pi_def:
  fam_pi A B r f <=>
    !x. if A r x then ?v. f x = SOME v /\ B (r,x) v else f x = NONE
End

Definition fam_lam_def:
  fam_lam A body r x = if A r x then SOME (body (r,x)) else NONE
End

Definition fam_app_def:
  fam_app f rx = THE (f (FST rx) (SND rx))
End

Theorem fam_pi_lambda_iff:
  fam_section G (fam_pi A B) (fam_lam A body) <=>
  fam_section (fam_ctx_ext G A) B body
Proof
  simp[fam_pi_def,fam_lam_def,fam_ctx_ext_def,fam_section_def,FORALL_PROD] >>
  metis_tac[]
QED

Theorem fam_pi_application:
  fam_section G (fam_pi A B) f ==>
  fam_section (fam_ctx_ext G A) B (fam_app f)
Proof
  simp[fam_section_def,fam_pi_def,fam_ctx_ext_def,fam_app_def,FORALL_PROD] >>
  rw[] >> first_x_assum drule >> disch_then (qspec_then `p_2` mp_tac) >> simp[] >>
  metis_tac[THE_DEF]
QED

Theorem fam_pi_beta:
  A r x ==> fam_app (fam_lam A body) (r,x) = body (r,x)
Proof
  simp[fam_app_def,fam_lam_def]
QED

Theorem fam_pi_eta:
  fam_pi A B r (f r) ==> fam_lam A (fam_app f) r = f r
Proof
  simp[fam_pi_def,fam_lam_def,fam_app_def,FUN_EQ_THM] >>
  rw[] >> metis_tac[THE_DEF]
QED

Theorem fam_pi_base_change:
  fam_reindex s (fam_pi A B) =
  fam_pi (fam_reindex s A) (fam_reindex (fam_lift s) B)
Proof
  simp[FUN_EQ_THM,fam_reindex_def,fam_lift_def,fam_pi_def]
QED

Theorem fam_lambda_base_change:
  fam_lam (fam_reindex s A) (body o fam_lift s) = fam_lam A body o s
Proof
  simp[FUN_EQ_THM,fam_reindex_def,fam_lam_def,fam_lift_def]
QED

Theorem fam_application_base_change:
  fam_app (f o s) = fam_app f o fam_lift s
Proof
  simp[FUN_EQ_THM,FORALL_PROD,fam_app_def,fam_lift_def]
QED

(* The input already returns a pair. Its projections give a dependent
   function and its evidence without selecting any merely existent value. *)
Theorem fam_constructive_choice:
  fam_pi A (fam_sigma B R) r pairs ==>
  fam_pi A B r (OPTION_MAP FST o pairs) /\
  fam_pi A (λ(q,x) z. R ((q,x),FST (THE (pairs x))) z) r
    (OPTION_MAP SND o pairs)
Proof
  simp[fam_pi_def,fam_sigma_def] >> rpt strip_tac >>
  Cases_on `A r x` >> first_x_assum (qspec_then `x` mp_tac) >> simp[] >>
  metis_tac[THE_DEF,optionTheory.OPTION_MAP_DEF]
QED

(* A package retains its source representation as well as a captured
   value. Splicing supplies an explicit parameter from the recipient. *)
Datatype:
  fam_capsule = FamCapsule 'syntax 'captured
End

Definition fam_quote_def:
  fam_quote code capture r = FamCapsule code (capture r)
End

Definition fam_splice_def:
  fam_splice run (FamCapsule code captured) d = run code (captured,d)
End

Definition fam_code_def:
  fam_code run D B r c <=> !d. D r d ==> ?v. fam_splice run c d = SOME v /\ B (r,d) v
End

Theorem fam_quote_intro:
  fam_section G (fam_code run D B) (fam_quote code capture) <=>
    !r d. G r /\ D r d ==> ?v. run code (capture r,d) = SOME v /\ B (r,d) v
Proof
  simp[fam_section_def,fam_code_def,fam_quote_def,fam_splice_def] >>
  metis_tac[]
QED

Theorem fam_splice_elimination:
  fam_section G (fam_code run D B) quoted /\ fam_section G D arg ==>
    !r. G r ==> ?v. fam_splice run (quoted r) (arg r) = SOME v /\ B (r,arg r) v
Proof
  simp[fam_section_def,fam_code_def] >> metis_tac[]
QED

Theorem fam_quote_splice_beta:
  fam_splice run (fam_quote code capture r) d = run code (capture r,d)
Proof
  simp[fam_quote_def,fam_splice_def]
QED

Theorem fam_code_base_change:
  fam_reindex s (fam_code run D B) =
  fam_code run (fam_reindex s D) (fam_reindex (fam_lift s) B)
Proof
  simp[FUN_EQ_THM,fam_code_def,fam_reindex_def,fam_lift_def]
QED

Theorem fam_quotation_substitution:
  fam_quote code capture o s = fam_quote code (capture o s)
Proof
  simp[FUN_EQ_THM,fam_quote_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "residentFamilies");
