Theory residentPresentation
Ancestors
  residentCalculus residentChecker combin list

(* An algebra for the constructor-preserving let-beta presentation. Facts
   retain both indices and their supplied evidence, even in open terms. *)
Datatype:
  pr_algebra = <| pr_num : num -> 'a; pr_add : 'a -> 'a -> 'a;
                 pr_fact : num -> num -> num -> 'a;
                 pr_seal : 'a -> 'a -> 'a -> 'a |>
End

Definition pr_interp_def[simp]:
  pr_interp m e (RVar i) = e i /\
  pr_interp m e (RLit n) = m.pr_num n /\
  pr_interp m e (RAdd a b) = m.pr_add (pr_interp m e a) (pr_interp m e b) /\
  pr_interp m e (RLet a b) = pr_interp m (rc_cons (pr_interp m e a) e) b /\
  pr_interp m e (RKnown r q p) = m.pr_fact r q p /\
  pr_interp m e (RSeal r q p) =
    m.pr_seal (pr_interp m e r) (pr_interp m e q) (pr_interp m e p)
End

Theorem pr_env_ren_up[local]:
  rc_cons x e o rc_up f = rc_cons x (e o f)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem pr_interp_ren:
  !t e f. pr_interp m e (rc_ren f t) = pr_interp m (e o f) t
Proof
  Induct >> simp[pr_env_ren_up]
QED

Theorem pr_env_sub_lift[local]:
  pr_interp m (rc_cons x e) o rc_lift s = rc_cons x (pr_interp m e o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[pr_interp_ren]
QED

Theorem pr_interp_sub:
  !t e s. pr_interp m e (rc_sub s t) = pr_interp m (pr_interp m e o s) t
Proof
  Induct >> simp[pr_env_sub_lift]
QED

Theorem pr_env_one:
  pr_interp m e o rc_one a = rc_cons (pr_interp m e a) e
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Theorem pr_interp_beta:
  pr_interp m e (RLet a b) = pr_interp m e (rc_sub (rc_one a) b)
Proof
  simp[pr_interp_sub,pr_env_one]
QED

Datatype:
  pr_nf = PVar num | PNum num | PAdd pr_nf pr_nf | PFact num num num
        | PSeal pr_nf pr_nf pr_nf
End

Definition pr_free_def:
  pr_free = <| pr_num := PNum; pr_add := PAdd; pr_fact := PFact; pr_seal := PSeal |>
End
Theorem pr_free_ops[simp]:
  pr_free.pr_num = PNum /\ pr_free.pr_add = PAdd /\
  pr_free.pr_fact = PFact /\ pr_free.pr_seal = PSeal
Proof
  simp[pr_free_def]
QED
Definition pr_normal_def:
  pr_normal t = pr_interp pr_free PVar t
End
Definition pr_fold_def[simp]:
  pr_fold m e (PVar i) = e i /\
  pr_fold m e (PNum n) = m.pr_num n /\
  pr_fold m e (PAdd a b) = m.pr_add (pr_fold m e a) (pr_fold m e b) /\
  pr_fold m e (PFact r q p) = m.pr_fact r q p /\
  pr_fold m e (PSeal r q p) =
    m.pr_seal (pr_fold m e r) (pr_fold m e q) (pr_fold m e p)
End
Definition pr_quote_def[simp]:
  pr_quote (PVar i) = RVar i /\
  pr_quote (PNum n) = RLit n /\
  pr_quote (PAdd a b) = RAdd (pr_quote a) (pr_quote b) /\
  pr_quote (PFact r q p) = RKnown r q p /\
  pr_quote (PSeal r q p) = RSeal (pr_quote r) (pr_quote q) (pr_quote p)
End

Theorem pr_map_cons[local]:
  f o rc_cons x g = rc_cons (f x) (f o g)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[]
QED

Theorem pr_fold_interp:
  !t E. pr_fold m e (pr_interp pr_free E t) = pr_interp m (pr_fold m e o E) t
Proof
  Induct >> simp[pr_map_cons]
QED

Theorem pr_fusion:
  pr_fold m e (pr_normal t) = pr_interp m e t
Proof
  `pr_fold m e o PVar = e` by simp[FUN_EQ_THM] >> simp[pr_normal_def,pr_fold_interp]
QED

Theorem pr_quote_section:
  !n. pr_normal (pr_quote n) = n
Proof
  simp[pr_normal_def] >> Induct >> simp[]
QED

Inductive pr_eq:
  (!t. pr_eq t t) /\
  (!t u. pr_eq t u ==> pr_eq u t) /\
  (!t u v. pr_eq t u /\ pr_eq u v ==> pr_eq t v) /\
  (!a b c d. pr_eq a c /\ pr_eq b d ==> pr_eq (RAdd a b) (RAdd c d)) /\
  (!a b c d. pr_eq a c /\ pr_eq b d ==> pr_eq (RLet a b) (RLet c d)) /\
  (!r q p s u w. pr_eq r s /\ pr_eq q u /\ pr_eq p w ==>
                 pr_eq (RSeal r q p) (RSeal s u w)) /\
  (!a b. pr_eq (RLet a b) (rc_sub (rc_one a) b))
End

Theorem pr_eq_sound:
  !t u. pr_eq t u ==> !e. pr_interp m e t = pr_interp m e u
Proof
  ho_match_mp_tac pr_eq_ind >> simp[pr_interp_sub,pr_env_one] >> metis_tac[]
QED

Theorem pr_open_lift[local]:
  rc_sub (rc_one (rc_sub s a)) o rc_lift s = rc_cons (rc_sub s a) s
Proof
  REWRITE_TAC[GSYM rc_one_natural] >> simp[rc_one_def,FUN_EQ_THM] >>
  Cases >> simp[]
QED

Theorem pr_let_open[local]:
  pr_eq (RLet (rc_sub s a) (rc_sub (rc_lift s) b))
        (rc_sub (rc_cons (rc_sub s a) s) b)
Proof
  mp_tac (Q.SPECL [`rc_sub s a`, `rc_sub (rc_lift s) b`] (last (CONJUNCTS pr_eq_rules))) >>
  simp[rc_sub_comp,pr_open_lift]
QED

Theorem pr_eq_cons[local]:
  pr_eq a (pr_quote u) /\ (!i. pr_eq (s i) (pr_quote (E i))) ==>
  !i. pr_eq (rc_cons a s i) (pr_quote (rc_cons u E i))
Proof
  strip_tac >> Cases >> simp[]
QED

Theorem pr_normalize_under:
  !t E s. (!i. pr_eq (s i) (pr_quote (E i))) ==>
          pr_eq (rc_sub s t) (pr_quote (pr_interp pr_free E t))
Proof
  Induct >> simp[] >> rpt strip_tac >>
  metis_tac[pr_eq_rules,pr_let_open,pr_eq_cons]
QED

Theorem pr_normalize:
  pr_eq t (pr_quote (pr_normal t))
Proof
  mp_tac (Q.SPECL [`t`, `PVar`, `RVar`] pr_normalize_under) >>
  simp[pr_normal_def,pr_eq_rules]
QED

Theorem pr_eq_iff_normal:
  pr_eq t u <=> pr_normal t = pr_normal u
Proof
  eq_tac >- metis_tac[pr_eq_sound,pr_normal_def] >>
  metis_tac[pr_normalize,pr_eq_rules]
QED

(* For each context and displayed OBJECT-SYNTAX type, the set of normal
   forms below represents the quotient of checker-accepted terms at that
   type. Membership retains the checked representative: the deliberately
   exact checker can distinguish a raw index from its let-normal form. *)
Definition pr_fibre_def:
  pr_fibre J G A n <=> ?t. rc_infer J G t = SOME A /\ pr_normal t = n
End

Theorem pr_fibre_repr:
  pr_fibre J G A n <=> ?t. rc_has J G t A /\ pr_normal t = n
Proof
  simp[pr_fibre_def,rc_infer_exact]
QED

Definition pr_hom_def:
  pr_hom J m h <=>
    (!G i A e. rc_lookup G i = SOME A ==>
        h G A (pr_normal (RVar i)) e = e i) /\
    (!G n e. h G RNat (pr_normal (RLit n)) e = m.pr_num n) /\
    (!G a b e. rc_has J G a RNat /\ rc_has J G b RNat ==>
        h G RNat (pr_normal (RAdd a b)) e =
        m.pr_add (h G RNat (pr_normal a) e) (h G RNat (pr_normal b) e)) /\
    (!G r q p e. J r q p ==>
        h G (RGround (RLit r) (RLit q)) (pr_normal (RKnown r q p)) e =
        m.pr_fact r q p) /\
    (!G r q p e. rc_has J G r RNat /\ rc_has J G q RNat /\ rc_has J G p (RGround r q) ==>
        h G (RGround r q) (pr_normal (RSeal r q p)) e =
        m.pr_seal (h G RNat (pr_normal r) e) (h G RNat (pr_normal q) e)
                  (h G (RGround r q) (pr_normal p) e)) /\
    (!G a b A B e. rc_has J G a A /\ rc_has J (A::G) b B ==>
        h G (rc_tsub (rc_one a) B) (pr_normal (RLet a b)) e =
        h (A::G) B (pr_normal b) (rc_cons (h G A (pr_normal a) e) e))
End

Theorem pr_fold_hom:
  pr_hom J m (λG A n e. pr_fold m e n)
Proof
  simp[pr_hom_def,pr_fusion]
QED

Theorem pr_unique_derivation:
  pr_hom J m h ==> !G t A. rc_has J G t A ==> !e.
    h G A (pr_normal t) e = pr_interp m e t
Proof
  strip_tac >> ho_match_mp_tac rc_has_strongind >>
  fs[pr_hom_def] >> rpt strip_tac >> simp[] >> metis_tac[]
QED

(* Existence and pointwise uniqueness. HOL functions are total; entries
   outside a checked fibre are observationally irrelevant. *)
Theorem pr_initial:
  pr_hom J m (λG A n e. pr_fold m e n) /\
  (!h G A n e. pr_hom J m h /\ pr_fibre J G A n ==>
               h G A n e = pr_fold m e n)
Proof
  simp[pr_fold_hom,pr_fibre_repr] >>
  metis_tac[pr_unique_derivation,pr_fusion]
QED

Theorem pr_checked_beta_quotient:
  rc_infer J G t = SOME A /\ rc_infer J G u = SOME A ==>
    ((pr_eq t u <=> pr_normal t = pr_normal u) /\
     pr_fibre J G A (pr_normal t) /\ pr_fibre J G A (pr_normal u))
Proof
  rw[pr_eq_iff_normal,pr_fibre_def] >> metis_tac[]
QED

(* A numeric-only evaluation erases sealing. Beta equality preserves
   the distinction even for two inhabitants of the very same checked type. *)
Theorem pr_receipt_distinction:
  J r q p ==>
    let t = RKnown r q p; u = RSeal (RLit r) (RLit q) t;
        A = RGround (RLit r) (RLit q) in
    rc_infer J [] t = SOME A /\ rc_infer J [] u = SOME A /\
    (!e. rc_eval e t = rc_eval e u) /\ ~pr_eq t u
Proof
  simp[rc_infer_def,pr_eq_iff_normal,pr_normal_def]
QED

(* The quotient's substitution action is a function on canonical
   representatives. Its computation is independent of the chosen raw lift. *)
Definition pr_nfsub_def:
  pr_nfsub s n = pr_fold pr_free s n
End

Theorem pr_fold_nfsub:
  !n. pr_fold m e (pr_nfsub s n) = pr_fold m (pr_fold m e o s) n
Proof
  simp[pr_nfsub_def] >> Induct >> simp[]
QED

Theorem pr_nfsub_identity:
  !n. pr_nfsub PVar n = n
Proof
  simp[pr_nfsub_def] >> Induct >> simp[]
QED

Theorem pr_nfsub_compose:
  pr_nfsub d (pr_nfsub s n) = pr_nfsub (pr_nfsub d o s) n
Proof
  simp[Once pr_nfsub_def,pr_fold_nfsub] >>
  simp[pr_nfsub_def,combinTheory.o_DEF]
QED

Theorem pr_normal_sub:
  pr_normal (rc_sub s t) = pr_nfsub (pr_normal o s) (pr_normal t)
Proof
  simp[pr_nfsub_def,pr_fusion,pr_normal_def,pr_interp_sub,combinTheory.o_DEF]
QED

Theorem pr_sub_respects:
  pr_eq t u /\ (!i. pr_eq (s i) (d i)) ==> pr_eq (rc_sub s t) (rc_sub d u)
Proof
  rw[pr_eq_iff_normal,pr_normal_sub] >>
  `pr_normal o s = pr_normal o d` by simp[FUN_EQ_THM] >> simp[]
QED

Theorem pr_fibre_reindex:
  rc_subok J D G s /\ pr_fibre J G A n ==>
  pr_fibre J D (rc_tsub s A) (pr_nfsub (pr_normal o s) n)
Proof
  rw[pr_fibre_repr] >> qexists_tac `rc_sub s t` >>
  simp[pr_normal_sub] >> metis_tac[rc_substitution]
QED

Theorem pr_normal_ops:
  pr_normal (RVar i) = PVar i /\
  pr_normal (RLit n) = PNum n /\
  pr_normal (RAdd a b) = PAdd (pr_normal a) (pr_normal b) /\
  pr_normal (RKnown nr nq np) = PFact nr nq np /\
  pr_normal (RSeal r q p) = PSeal (pr_normal r) (pr_normal q) (pr_normal p) /\
  pr_normal (RLet a b) = pr_nfsub (rc_cons (pr_normal a) PVar) (pr_normal b)
Proof
  simp[pr_nfsub_def,pr_fusion,pr_normal_def]
QED

(* Predicate elimination on the checked quotient with motive M(G,A,n).
   Its let premise extends the telescope and substitutes both in the
   result index and in the class. No choice of derivation enters M. *)
Theorem pr_fibre_induction:
  (!G i A. rc_lookup G i = SOME A ==> M G A (PVar i)) /\
  (!G n. M G RNat (PNum n)) /\
  (!G a b. rc_has J G a RNat /\ rc_has J G b RNat /\
       M G RNat (pr_normal a) /\ M G RNat (pr_normal b) ==>
       M G RNat (PAdd (pr_normal a) (pr_normal b))) /\
  (!G r q p. J r q p ==> M G (RGround (RLit r) (RLit q)) (PFact r q p)) /\
  (!G r q p. rc_has J G r RNat /\ rc_has J G q RNat /\ rc_has J G p (RGround r q) /\
       M G RNat (pr_normal r) /\ M G RNat (pr_normal q) /\
       M G (RGround r q) (pr_normal p) ==>
       M G (RGround r q) (PSeal (pr_normal r) (pr_normal q) (pr_normal p))) /\
  (!G a b A B. rc_has J G a A /\ rc_has J (A::G) b B /\
       M G A (pr_normal a) /\ M (A::G) B (pr_normal b) ==>
       M G (rc_tsub (rc_one a) B) (pr_nfsub (rc_cons (pr_normal a) PVar) (pr_normal b))) ==>
  !G A n. pr_fibre J G A n ==> M G A n
Proof
  strip_tac >>
  `!G t A. rc_has J G t A ==> M G A (pr_normal t)` suffices_by metis_tac[pr_fibre_repr] >>
  ho_match_mp_tac rc_has_strongind >> simp[pr_normal_ops] >> metis_tac[]
QED

(* Normalizing the expression without normalizing the surrounding telescope
   can expose two beta-equivalent but syntactically distinct ground indices.
   The normalized class has a checked representative even in this case. *)
Theorem pr_exact_readback_boundary:
  let i = RLet (RLit 0) (RVar 0); A = RGround i i;
      G = [A]; t = RSeal i i (RVar 0) in
  rc_infer J G t = SOME A /\
  pr_fibre J G A (pr_normal t) /\
  rc_infer J G (pr_quote (pr_normal t)) = NONE
Proof
  simp_tac (srw_ss()) [LET_THM] >> conj_asm1_tac
  >- simp[rc_infer_def,rc_one_def]
  >> conj_tac >- metis_tac[pr_fibre_def] >>
  simp[rc_infer_def,pr_normal_def,rc_one_def]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
                 (DB.thms "residentPresentation");
