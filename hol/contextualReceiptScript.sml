Theory contextualReceipt
Ancestors
  residentCalculus fiberTwoCells list option arithmetic combin

(* Act on constants naming an admitted receipt. De Bruijn indices and
   ordinary numeric literals have distinct constructors and keep their
   meaning. Source substitution continues under a let. *)
Definition reprove_def[simp]:
  reprove k (RVar i) = RVar i /\
  reprove k (RLit n) = RLit n /\
  reprove k (RAdd a b) = RAdd (reprove k a) (reprove k b) /\
  reprove k (RLet a b) = RLet (reprove k a) (reprove k b) /\
  reprove k (RKnown r q p) = RKnown r q (k r q p) /\
  reprove k (RSeal r q p) = RSeal (reprove k r) (reprove k q) (reprove k p)
End

Definition reprove_type_def[simp]:
  reprove_type k RNat = RNat /\
  reprove_type k (RGround r q) = RGround (reprove k r) (reprove k q)
End

Theorem reprove_renaming:
  !t s. reprove k (rc_ren s t) = rc_ren s (reprove k t)
Proof
  Induct >> simp[]
QED

Theorem reprove_lift:
  reprove k o rc_lift s = rc_lift (reprove k o s)
Proof
  simp[FUN_EQ_THM] >> Cases >> simp[reprove_renaming]
QED

Theorem reprove_substitution:
  !t s. reprove k (rc_sub s t) = rc_sub (reprove k o s) (reprove k t)
Proof
  Induct >> simp[reprove_lift]
QED

Theorem reprove_type_substitution:
  reprove_type k (rc_tsub s A) = rc_tsub (reprove k o s) (reprove_type k A)
Proof
  Cases_on `A` >> simp[reprove_substitution]
QED

Theorem reprove_type_renaming:
  reprove_type k (rc_tren s A) = rc_tren s (reprove_type k A)
Proof
  Cases_on `A` >> simp[reprove_renaming]
QED

Theorem reprove_open:
  reprove k o rc_one a = rc_one (reprove k a)
Proof
  simp[FUN_EQ_THM,rc_one_def] >> Cases >> simp[]
QED

Theorem reprove_lookup:
  !G i. rc_lookup (MAP (reprove_type k) G) i =
        OPTION_MAP (reprove_type k) (rc_lookup G i)
Proof
  Induct >> simp[] >> gen_tac >> Cases_on `i` >> simp[reprove_type_renaming] >>
  Cases_on `rc_lookup G n` >> simp[reprove_type_renaming]
QED

Theorem reprove_preserves_typing:
  (!r q p. J r q p ==> J2 r q (k r q p)) ==>
  !G t A. rc_has J G t A ==>
    rc_has J2 (MAP (reprove_type k) G) (reprove k t) (reprove_type k A)
Proof
  strip_tac >> ho_match_mp_tac rc_has_ind >> simp[] >> rpt strip_tac
  >- (`rc_lookup (MAP (reprove_type k) G) i = SOME (reprove_type k A)`
        by simp[reprove_lookup] >> metis_tac[rc_has_rules])
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >- metis_tac[rc_has_rules]
  >> simp[reprove_type_substitution,reprove_open] >> metis_tac[rc_has_rules]
QED

Theorem reprove_preserves_type_formation:
  (!r q p. J r q p ==> J2 r q (k r q p)) ==>
  (rc_wft J G A ==> rc_wft J2 (MAP (reprove_type k) G) (reprove_type k A))
Proof
  strip_tac >> Cases_on `A` >> simp[] >> strip_tac >>
  metis_tac[reprove_preserves_typing,reprove_type_def]
QED

Theorem reprove_preserves_context:
  (!r q p. J r q p ==> J2 r q (k r q p)) ==>
  !G. rc_wfctx J G ==> rc_wfctx J2 (MAP (reprove_type k) G)
Proof
  strip_tac >> Induct >> simp[] >> metis_tac[reprove_preserves_type_formation]
QED

Theorem reprove_composition:
  !t. reprove d (reprove c t) = reprove (\r q p. d r q (c r q p)) t
Proof
  Induct >> simp[]
QED

Theorem reprove_agree_on_admitted:
  (!r q p. J r q p ==> k r q p = l r q p) ==>
  !G t A. rc_has J G t A ==> reprove k t = reprove l t
Proof
  strip_tac >> ho_match_mp_tac rc_has_ind >> simp[]
QED

Theorem reprove_identity:
  !t. reprove (\r q p. p) t = t
Proof
  Induct >> simp[]
QED

(* A query instance names an object pos r q of the source fiber.  An
   admitted certificate is a displayed arrow from its origin to the
   interpretation of that query under the current transport functor. *)
Definition admission_fiber_def:
  admission_fiber D origin pos f r q p =
     D.gh (origin r q) (f.fv (pos r q)) p
End

Definition shift_label_def:
  shift_label D pos a r q p = receipt_shift D a (pos r q) p
End

Theorem shift_label_preserves_admission:
  g_laws D /\ cell_between C D f g a ==>
  !r q p. admission_fiber D origin pos f r q p ==>
    admission_fiber D origin pos g r q (shift_label D pos a r q p)
Proof
  simp[admission_fiber_def,shift_label_def] >> metis_tac[receipt_changes_boundary]
QED

Theorem typed_program_along_cell:
  g_laws D /\ cell_between C D f g a ==>
  !G t A. rc_has (admission_fiber D origin pos f) G t A ==>
    rc_has (admission_fiber D origin pos g)
           (MAP (reprove_type (shift_label D pos a)) G)
           (reprove (shift_label D pos a) t) (reprove_type (shift_label D pos a) A)
Proof
  strip_tac >>
  `!r q p. admission_fiber D origin pos f r q p ==>
             admission_fiber D origin pos g r q (shift_label D pos a r q p)`
             by metis_tac[shift_label_preserves_admission] >>
  drule reprove_preserves_typing >> simp[]
QED

Theorem compose_program_transports:
  g_laws D ==>
   reprove (shift_label D pos b) (reprove (shift_label D pos a) t) =
   reprove (shift_label D pos (cf_vert D a b)) t
Proof
  strip_tac >> simp[reprove_composition] >> AP_THM_TAC >> AP_TERM_TAC >>
  simp[FUN_EQ_THM,shift_label_def,receipt_shift_composes]
QED

Theorem reprove_inverse_on_admitted:
  (!r q p. J r q p ==> d r q (c r q p) = p) ==>
  !G t A. rc_has J G t A ==> reprove d (reprove c t) = t
Proof
  strip_tac >> ho_match_mp_tac rc_has_ind >> simp[]
QED

Theorem typed_program_transport_roundtrip:
  g_laws D /\ cell_between C D f g a ==>
  !G t A. rc_has (admission_fiber D origin pos f) G t A ==>
   reprove (shift_label D pos (cf_inv D a)) (reprove (shift_label D pos a) t) = t
Proof
  strip_tac >>
  `!r q p. admission_fiber D origin pos f r q p ==>
     shift_label D pos (cf_inv D a) r q (shift_label D pos a r q p) = p`
    by (simp[shift_label_def,admission_fiber_def] >> metis_tac[receipt_shift_roundtrip]) >>
  drule reprove_inverse_on_admitted >> simp[]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "contextualReceipt");
