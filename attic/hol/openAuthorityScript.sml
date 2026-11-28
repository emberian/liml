Theory openAuthority
Ancestors
  frontierReplay regraftGuard list option pair pred_set sum

(* A possible history h contains the full run. A and B can inspect different
   projections, but both can inspect the same named statement/ticket/turn.
   Work on the image of feasible histories: two observations need not occur
   jointly merely because each is reachable. *)
Definition oa_seen_def:
  oa_seen possible accepts tag view t x <=>
    ?h. possible h /\ accepts h /\ tag h = t /\ view h = x
End

Definition oa_shadow_def:
  oa_shadow possible accepts tag left right h <=>
    oa_seen possible accepts tag left (tag h) (left h) /\
    oa_seen possible accepts tag right (tag h) (right h)
End

Definition oa_mixing_def:
  oa_mixing possible accepts tag left right <=>
    !h a b. possible h /\ possible a /\ possible b /\ accepts a /\ accepts b /\
      tag a = tag h /\ tag b = tag h /\ left a = left h /\ right b = right h ==>
      accepts h
End

Theorem oa_representable:
  (?L R. !h. possible h ==>
     (accepts h <=> L (tag h) (left h) /\ R (tag h) (right h))) <=>
  oa_mixing possible accepts tag left right
Proof
  eq_tac >- (rw[oa_mixing_def] >> metis_tac[]) >>
  strip_tac >>
  qexistsl_tac [`oa_seen possible accepts tag left`,`oa_seen possible accepts tag right`] >>
  fs[oa_mixing_def,oa_seen_def] >> metis_tac[]
QED

(* If both local checks admit every genuine enactment, their conjunction must
   also admit all mixed histories in the shadow. This makes a counterexample
   to mixing an impossibility for EVERY pair of local admission algorithms. *)
Theorem oa_least_local_envelope:
  (!h. possible h /\ accepts h ==> L (tag h) (left h) /\ R (tag h) (right h)) ==>
  !h. oa_shadow possible accepts tag left right h ==> L (tag h) (left h) /\ R (tag h) (right h)
Proof
  simp[oa_shadow_def,oa_seen_def] >> metis_tac[]
QED

Theorem oa_envelope_exact:
  (!h. possible h ==> (oa_shadow possible accepts tag left right h <=> accepts h)) <=>
  oa_mixing possible accepts tag left right
Proof
  simp[oa_shadow_def,oa_seen_def,oa_mixing_def] >> metis_tac[]
QED

Theorem oa_disclosing_refines:
  oa_shadow possible accepts detailed left right h ==>
  oa_shadow possible accepts (forget o detailed) left right h
Proof
  simp[oa_shadow_def,oa_seen_def] >> metis_tac[]
QED

(* A holder may hide a receipt after both vats have checked it. Pushing
   existential hiding into each local checker separately is exact precisely
   when the two nonempty sets of candidate witnesses intersect at this cut. *)
Definition oa_joint_def:
  oa_joint lhs rhs p q <=> ?w. lhs p w /\ rhs q w
End

Definition oa_erased_def:
  oa_erased lhs rhs p q <=> (?w. lhs p w) /\ (?w. rhs q w)
End

Theorem oa_hiding_exact:
  ((!p q. possible p q ==>
       (oa_erased lhs rhs p q <=> oa_joint lhs rhs p q)) <=>
   (!p q. possible p q /\ oa_erased lhs rhs p q ==>
       {w | lhs p w} INTER {w | rhs q w} <> {}))
Proof
  simp[oa_joint_def,oa_erased_def,EXTENSION] >> metis_tac[]
QED

(* Compose independent refinements on either side before the shared turn
   is hidden. The resulting program must retain the SAME middle witness. *)
Definition oa_then_def:
  oa_then f g x z <=> ?y. f x y /\ g y z
End

Theorem oa_joint_paste:
  oa_joint (oa_then f lhs) (oa_then g rhs) x y <=>
    ?a b. f x a /\ g y b /\ oa_joint lhs rhs a b
Proof
  simp[oa_then_def,oa_joint_def] >> metis_tac[]
QED

(* The concrete leaf is a candidate from a particular completed adaptive
   continuation. The interpreters AND the live owner grant are inputs. *)
Definition oa_offer_def:
  oa_offer step db start tape current version active t <=>
    ?u cap expected ready. af_run step db start tape u /\
      step u = INL (t,cap,expected,ready) /\
      regraft_decision cap current expected version active ready = 0
End

Theorem oa_offer_unique:
  oa_offer step db start tape cap v active t /\
  oa_offer step db start tape cap v active t' ==> t = t'
Proof
  simp[oa_offer_def,af_run_def] >> metis_tac[SOME_11,INL_11,PAIR_EQ]
QED

Theorem oa_offer_splice:
  af_run step old start prefix u ==>
  (oa_offer step db start (prefix ++ suffix) current ver active t <=>
   (!k. k IN af_reads prefix ==> db k = old k) /\
   oa_offer step db u suffix current ver active t)
Proof
  strip_tac >> drule af_regraft_continue >>
  disch_then (fn h => simp[oa_offer_def,h]) >> metis_tac[]
QED

(* Archive the two historical prefixes separately. Each may be regrafted
   at a different new cut. Return the common statement only after both
   residuals are accepted with their respective live grants. *)
Theorem oa_joint_splice:
  af_run s old x a u /\ af_run s' old' y b v ==>
  ((?t. oa_offer s db x (a ++ c) g ver active t /\
        oa_offer s' db' y (b ++ d) g' ver' active' t) <=>
   (!k. k IN af_reads a ==> db k = old k) /\
   (!k. k IN af_reads b ==> db' k = old' k) /\
   ?t. oa_offer s db u c g ver active t /\
       oa_offer s' db' v d g' ver' active' t)
Proof
  strip_tac >>
  `!t. oa_offer s db x (a ++ c) g ver active t <=>
       (!k. k IN af_reads a ==> db k = old k) /\ oa_offer s db u c g ver active t`
    by (gen_tac >> irule oa_offer_splice >> simp[]) >>
  `!t. oa_offer s' db' y (b ++ d) g' ver' active' t <=>
       (!k. k IN af_reads b ==> db' k = old' k) /\ oa_offer s' db' v d g' ver' active' t`
    by (gen_tac >> irule oa_offer_splice >> simp[]) >>
  simp[] >> metis_tac[]
QED

Theorem oa_live_leaf:
  af_run step db x tape u /\ step u = INL (t,[w;a;k;e],expected,ready) ==>
  (oa_offer step db x tape [w';a';k';e'] version active turn <=>
   turn = t /\ w = w' /\ a = a' /\ k = k' /\ e = e' /\
   active /\ expected = version /\ ready)
Proof
  simp[oa_offer_def,af_run_def] >> rw[] >>
  simp[admit_regraft_iff] >> metis_tac[SOME_11,INL_11,PAIR_EQ,admit_regraft_iff]
QED

(* Two vats both observed and accepted a valid turn. Their observations,
   authority epochs, versions and local approval bits all pass. The actual
   continuation at the reply chooses which turn the local offer names. *)
Definition oa_bit_step_def:
  oa_bit_step (NONE:bool option) = INR ((),SOME) /\
  oa_bit_step (SOME b) = INL (b,[0n;0;0;0],0n,T)
End

Definition oa_bit_offer_def:
  oa_bit_offer b = oa_offer oa_bit_step (λk. SOME b) NONE [((),b)] [0;0;0;0] 0 T
End

Theorem oa_bit_exact:
  oa_bit_offer b t <=> t = b
Proof
  simp[oa_bit_offer_def,oa_offer_def,af_run_def,af_control_def,af_next_def,
       oa_bit_step_def,af_valid_def,regraft_decision_def] >> metis_tac[]
QED

Theorem oa_unbound_accepts_incoherent:
  oa_erased oa_bit_offer oa_bit_offer F T /\
  ~oa_joint oa_bit_offer oa_bit_offer F T /\
  (!t. oa_joint oa_bit_offer oa_bit_offer t t)
Proof
  simp[oa_joint_def,oa_erased_def,oa_bit_exact]
QED

(* On the very same executable leaves, no complete local pair can
   recover shared-turn admission from just its own observed reply. *)
Theorem oa_unbound_no_local_algorithm:
  ~(?L R. !p q. oa_joint oa_bit_offer oa_bit_offer p q <=> L p /\ R q)
Proof
  strip_tac >>
  `L F /\ R F /\ L T /\ R T` by metis_tac[oa_unbound_accepts_incoherent] >>
  metis_tac[oa_unbound_accepts_incoherent]
QED
