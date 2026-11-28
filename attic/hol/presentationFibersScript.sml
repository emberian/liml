Theory presentationFibers
Ancestors
  residentPresentation residentCalculus residentChecker residentConversion residentConvertedTyping pair

(* A predicate on the carrier interprets RNat. A family indexed by two
   carrier values interprets RGround. Each algebra chooses the values of
   its own evidence and seals, subject to these four introduction rules. *)
Definition pf_model_def:
  pf_model J m N H <=>
    (!n. N (m.pr_num n)) /\
    (!x y. N x /\ N y ==> N (m.pr_add x y)) /\
    (!r q p. J r q p ==> H (m.pr_num r) (m.pr_num q) (m.pr_fact r q p)) /\
    (!r q p. N r /\ N q /\ H r q p ==> H r q (m.pr_seal r q p))
End

Definition pf_fiber_def[simp]:
  pf_fiber m N H e RNat v = N v /\
  pf_fiber m N H e (RGround r q) v = H (pr_interp m e r) (pr_interp m e q) v
End

Definition pf_env_def[simp]:
  pf_env m N H [] e = T /\
  pf_env m N H (A::G) e =
    (pf_env m N H G (e o SUC) /\ pf_fiber m N H (e o SUC) A (e 0))
End

Theorem pf_reindex:
  pf_fiber m N H e (rc_tsub s A) = pf_fiber m N H (pr_interp m e o s) A
Proof
  Cases_on `A` >> simp[FUN_EQ_THM,pr_interp_sub]
QED

Theorem pf_rename:
  pf_fiber m N H e (rc_tren f A) = pf_fiber m N H (e o f) A
Proof
  Cases_on `A` >> simp[FUN_EQ_THM,pr_interp_ren]
QED

Theorem pf_lookup:
  !G i A e. pf_env m N H G e /\ rc_lookup G i = SOME A ==>
    pf_fiber m N H e A (e i)
Proof
  Induct >> simp[] >> Cases_on `i` >> simp[pf_rename] >>
  rpt strip_tac >> gvs[AllCaseEqs(),pf_rename] >>
  first_x_assum (qspecl_then [`n`,`z`,`e o SUC`] mp_tac) >> simp[]
QED

Theorem pf_soundness:
  pf_model J m N H ==>
    !G t A. rc_has J G t A ==> !e. pf_env m N H G e ==>
      pf_fiber m N H e A (pr_interp m e t)
Proof
  strip_tac >> fs[pf_model_def] >> ho_match_mp_tac rc_has_ind >>
  simp[pf_reindex,pr_env_one,pr_interp_def] >> rpt strip_tac >>
  metis_tac[pf_lookup]
QED

Theorem pf_normal_form_soundness:
  pf_model J m N H /\ rc_has J G t A /\ pf_env m N H G e ==>
    pf_fiber m N H e A (pr_fold m e (pr_normal t))
Proof
  metis_tac[pf_soundness,pr_fusion]
QED

Theorem pf_checker_soundness:
  rc_decide facts G t A /\ pf_model (rc_admits facts) m N H /\ pf_env m N H G e ==>
    pf_fiber m N H e A (pr_interp m e t)
Proof
  metis_tac[rc_decide_exact,pf_soundness]
QED

(* The intrinsic semantic tag of a fact carries its address. The payload
   still erases to exactly the original operational evaluator. *)
Definition pf_receipt_def:
  pf_receipt : (num # (num # num) option) pr_algebra =
    <| pr_num := λn. (n,NONE);
       pr_add := λx y. (FST x + FST y,NONE);
       pr_fact := λr q p. (p,SOME (r,q));
       pr_seal := λr q p. p |>
End

Theorem pf_receipt_operations[simp]:
  pf_receipt.pr_num n = (n,NONE) /\
  pf_receipt.pr_add x y = (FST x + FST y,NONE) /\
  pf_receipt.pr_fact r q p = (p,SOME (r,q)) /\
  pf_receipt.pr_seal x y z = z
Proof
  simp[pf_receipt_def]
QED

Definition pf_plain_def:
  pf_plain x <=> SND x = NONE
End
Definition pf_ground_def:
  pf_ground J r q p <=>
    SND p = SOME (FST r,FST q) /\ J (FST r) (FST q) (FST p)
End

Theorem pf_receipt_model:
  pf_model J pf_receipt pf_plain (pf_ground J)
Proof
  simp[pf_model_def,pf_plain_def,pf_ground_def,pf_receipt_def]
QED

Theorem pf_map_cons[local]:
  f o rc_cons x e = rc_cons (f x) (f o e)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem pf_receipt_erasure:
  !t e. FST (pr_interp pf_receipt e t) = rc_eval (FST o e) t
Proof
  Induct >> simp[pr_interp_def,pf_map_cons]
QED

Theorem pf_ground_origin:
  rc_has J G t (RGround r q) /\ pf_env pf_receipt pf_plain (pf_ground J) G e ==>
  pr_interp pf_receipt e t =
    (rc_eval (FST o e) t, SOME (rc_eval (FST o e) r,rc_eval (FST o e) q)) /\
  J (rc_eval (FST o e) r) (rc_eval (FST o e) q) (rc_eval (FST o e) t)
Proof
  strip_tac >>
  `pf_fiber pf_receipt pf_plain (pf_ground J) e (RGround r q)
     (pr_interp pf_receipt e t)` by metis_tac[pf_receipt_model,pf_soundness] >>
  fs[pf_ground_def,pf_receipt_erasure] >>
  metis_tac[pairTheory.PAIR,pf_receipt_erasure]
QED

Theorem pf_checked_ground_origin:
  rc_decide facts [] t (RGround r q) ==>
  pr_interp pf_receipt e t =
    (rc_eval (FST o e) t, SOME (rc_eval (FST o e) r,rc_eval (FST o e) q)) /\
  MEM (rc_eval (FST o e) r,rc_eval (FST o e) q,rc_eval (FST o e) t) facts
Proof
  strip_tac >>
  irule (REWRITE_RULE [rc_admits_def] (Q.INST [`J` |-> `rc_admits facts`, `G` |-> `[]`] pf_ground_origin)) >>
  fs[rc_decide_exact]
QED

Theorem pf_distinct_origin_same_payload:
  (r1 <> r2 \/ q1 <> q2) ==>
  rc_eval u (RKnown r1 q1 p) = rc_eval u (RKnown r2 q2 p) /\
  pr_interp pf_receipt e (RKnown r1 q1 p) <> pr_interp pf_receipt e (RKnown r2 q2 p) /\
  ~pf_fiber pf_receipt pf_plain (pf_ground J) e (RGround (RLit r2) (RLit q2))
      (pr_interp pf_receipt e (RKnown r1 q1 p))
Proof
  simp[pr_interp_def,pf_ground_def,pf_receipt_def] >> metis_tac[]
QED

(* An arbitrary algebra may distinguish constructor orders that additive
   conversion identifies. Converted programs are admitted precisely here
   by requiring each conversion step to preserve the model's indexed fiber. *)
Definition pf_converts_def:
  pf_converts m N H <=>
    !e A B. cv_type_equal A B ==> pf_fiber m N H e A = pf_fiber m N H e B
End

Theorem pf_converted_soundness:
  pf_model J m N H /\ pf_converts m N H ==>
    !G t A. cv_synth J G t A ==> !e. pf_env m N H G e ==>
      pf_fiber m N H e A (pr_interp m e t)
Proof
  strip_tac >> fs[pf_model_def] >> ho_match_mp_tac cv_synth_ind >>
  simp[pf_reindex,pr_env_one,pr_interp_def] >> rpt strip_tac >>
  metis_tac[pf_lookup,pf_env_def,rc_env_tail,rc_cons_def,pf_fiber_def,pf_converts_def]
QED

Theorem pf_converted_checker:
  cv_decide facts G t A /\ pf_model (rc_admits facts) m N H /\ pf_converts m N H /\
  pf_env m N H G e ==> pf_fiber m N H e A (pr_fold m e (pr_normal t))
Proof
  rw[cv_decide_exact,cv_accept_def,pr_fusion] >>
  metis_tac[pf_converted_soundness,pf_converts_def]
QED

Theorem pf_receipt_converts:
  pf_converts pf_receipt pf_plain (pf_ground J)
Proof
  rw[pf_converts_def] >> Cases_on `A` >> Cases_on `B` >>
  fs[cv_type_equal_def,cv_index_equal_exact,FUN_EQ_THM,pf_ground_def,pf_receipt_erasure]
QED

Theorem pf_converted_ground_origin:
  cv_decide facts G t (RGround r q) /\
  pf_env pf_receipt pf_plain (pf_ground (rc_admits facts)) G e ==>
  pr_fold pf_receipt e (pr_normal t) =
    (rc_eval (FST o e) t, SOME (rc_eval (FST o e) r,rc_eval (FST o e) q)) /\
  MEM (rc_eval (FST o e) r,rc_eval (FST o e) q,rc_eval (FST o e) t) facts
Proof
  strip_tac >>
  `pf_fiber pf_receipt pf_plain (pf_ground (rc_admits facts)) e (RGround r q)
     (pr_fold pf_receipt e (pr_normal t))`
    by metis_tac[pf_converted_checker,pf_receipt_converts,pf_receipt_model] >>
  gvs[pr_fusion,pf_ground_def,pf_receipt_erasure,rc_admits_def] >>
  metis_tac[pairTheory.PAIR,pf_receipt_erasure]
QED

Theorem pf_env_from_lookups:
  !G e. (!i B. rc_lookup G i = SOME B ==> pf_fiber m N H e B (e i)) ==>
        pf_env m N H G e
Proof
  Induct >> simp[] >> rpt strip_tac
  >- (first_x_assum irule >> rpt strip_tac >>
      `rc_lookup (h::G) (SUC i) = SOME (rc_tren SUC B)` by simp[] >>
      metis_tac[pf_rename,combinTheory.o_THM])
  >> `rc_lookup (h::G) 0 = SOME (rc_tren SUC h)` by simp[] >>
     metis_tac[pf_rename]
QED

Theorem pf_substitution_valuation:
  rc_subok J D G s /\ pf_model J m N H /\ pf_env m N H D e ==>
    pf_env m N H G (pr_interp m e o s)
Proof
  rw[rc_subok_def] >> irule pf_env_from_lookups >>
  simp[] >> metis_tac[pf_soundness,pf_reindex]
QED

(* Every interpretation respecting the constructors lands in the declared
   family, even though pr_hom does not require that as an axiom. *)
Theorem pf_initial:
  pf_model J m N H ==>
  pr_hom J m (λG A n e. pr_fold m e n) /\
  (!h G A n e. pr_hom J m h /\ pr_fibre J G A n /\ pf_env m N H G e ==>
    h G A n e = pr_fold m e n /\ pf_fiber m N H e A (h G A n e))
Proof
  strip_tac >> conj_tac >- simp[pr_fold_hom] >>
  metis_tac[pr_initial,pr_fibre_repr,pf_normal_form_soundness]
QED

(* This model observes the syntax of a root. Its closure under the exact
   typing rules admits the fact at root 2, whereas affine conversion also
   accepts that fact at 1+1. This exhibits the need for pf_converts. *)
Definition pf_literal_root_def:
  pf_literal_root r (q:pr_nf) (p:pr_nf) <=> r = PNum 2
End

Theorem pf_conversion_boundary:
  let facts = [(2,4,7)];
      a = RAdd (RLit 1) (RLit 1);
      t = RKnown 2 4 7;
      A = RGround a (RLit 4)
  in cv_decide facts [] t A /\
     pf_model (rc_admits facts) pr_free (λv. T) pf_literal_root /\
     ~pf_fiber pr_free (λv. T) pf_literal_root e A (pr_interp pr_free e t) /\
     ~pf_converts pr_free (λv. T) pf_literal_root
Proof
  simp[LET_THM,pf_model_def,rc_admits_def,pf_literal_root_def] >>
  conj_tac >- EVAL_TAC >> strip_tac >>
  fs[pf_converts_def] >>
  first_x_assum (qspecl_then [`e`,`RGround (RLit 2) (RLit 4)`,
     `RGround (RAdd (RLit 1) (RLit 1)) (RLit 4)`] mp_tac) >>
  simp[cv_type_equal_def,cv_index_equal_exact,FUN_EQ_THM,pf_literal_root_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "presentationFibers");
