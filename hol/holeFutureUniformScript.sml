Theory holeFutureUniform
Ancestors
  holeAffineGuard holeDonation holeProtocol replyProtocolObservation replyProtocolCut requestTransport
  residentConversion residentCalculus list pair option arithmetic

(* A branch carries exact numerical facts for affine terms and signed
   comparisons. All lookups use equality of affine denotations. *)
Definition hfu_number_def:
  hfu_number pins t =
    case FIND (λ(s,n). cv_index_equal s t) pins of SOME (_,n) => SOME n
    | NONE => let n = rc_eval cv_zero t in
                if cv_index_equal t (RLit n) then SOME n else NONE
End

Definition hfu_pins_def:
  hfu_pins e pins <=> !s n. MEM (s,n) pins ==> rc_eval e s = n
End

Triviality hfu_found:
  !xs x. FIND P xs = SOME x ==> P x /\ MEM x xs
Proof Induct >> simp[FIND_thm] >> rw[] >> gvs[] >> metis_tac[]
QED

Theorem hfu_number_sound:
  hfu_pins e pins /\ hfu_number pins t = SOME n ==> rc_eval e t = n
Proof
  simp[hfu_number_def,LET_THM] >> Cases_on `FIND (λ(s,n). cv_index_equal s t) pins` >>
  simp[] >- (rw[cv_index_equal_exact] >> metis_tac[rc_eval_def]) >>
  PairCases_on `x` >> simp[] >>
  drule hfu_found >> simp[hfu_pins_def,cv_index_equal_exact] >> metis_tac[]
QED

Definition hfu_learn_def:
  hfu_learn pins a b =
    case hfu_number pins a of SOME n => (b,n)::pins
    | NONE => case hfu_number pins b of SOME n => (a,n)::pins | NONE => pins
End

Theorem hfu_learn_sound:
  hfu_pins e pins /\ rc_eval e a = rc_eval e b ==> hfu_pins e (hfu_learn pins a b)
Proof
  rw[hfu_learn_def] >> BasicProvers.every_case_tac >>
  imp_res_tac hfu_number_sound >> gvs[hfu_pins_def] >> metis_tac[PAIR_EQ]
QED

Definition hfu_log_def:
  hfu_log e guards <=> !v a b. MEM (v,a,b) guards ==> (v <=> rc_eval e a = rc_eval e b)
End

Definition hfu_same_def:
  hfu_same a b x y <=>
    (cv_index_equal a x /\ cv_index_equal b y) \/
    (cv_index_equal a y /\ cv_index_equal b x)
End

Definition hfu_guard_def:
  hfu_guard pins guards a b =
    if cv_index_equal a b then SOME T else
    case FIND (λ(v,x,y). hfu_same a b x y) guards of SOME (v,_,_) => SOME v
    | NONE => case (hfu_number pins a,hfu_number pins b) of
        (SOME x,SOME y) => SOME (x = y) | _ => NONE
End

Theorem hfu_guard_sound:
  hfu_pins e pins /\ hfu_log e guards /\ hfu_guard pins guards a b = SOME v ==>
  (v <=> rc_eval e a = rc_eval e b)
Proof
  Cases_on `cv_index_equal a b` >- (simp[hfu_guard_def] >> fs[cv_index_equal_exact]) >>
  Cases_on `FIND (λ(v,x,y). hfu_same a b x y) guards` >> simp[hfu_guard_def]
  >- (BasicProvers.every_case_tac >> simp[] >> metis_tac[hfu_number_sound]) >>
  PairCases_on `x` >> simp[] >> drule hfu_found >>
  simp[hfu_same_def,cv_index_equal_exact,hfu_log_def] >> metis_tac[]
QED

(* Use a pinned numeral when reopening a hole variable on this branch.
   rc_sub lifts the substitution across Let; a bound occurrence cannot
   accidentally acquire the value of a free hole. *)
Definition hfu_pin_var_def:
  hfu_pin_var pins i =
    case hfu_number pins (RVar i) of SOME n => RLit n | NONE => RVar i
End

Definition hfu_specialize_def:
  hfu_specialize pins t =
    if NULL pins then t else rc_sub (hfu_pin_var pins) t
End

Theorem hfu_specialize_sound:
  hfu_pins e pins ==> rc_eval e (hfu_specialize pins t) = rc_eval e t
Proof
  strip_tac >>
  `rc_eval e o hfu_pin_var pins = e` by
    (simp[FUN_EQ_THM,hfu_pin_var_def] >> gen_tac >>
     Cases_on `hfu_number pins (RVar x)` >> simp[] >>
     drule_all hfu_number_sound >> simp[]) >>
  Cases_on `NULL pins` >> simp[hfu_specialize_def,rc_eval_sub]
QED

(* The false-child address is a portable request to verify the skipped
   equation. Previously decided guards retain their exact meaning. *)
Definition hfu_false_def:
  hfu_false pins guards a b =
    case hfu_guard pins guards a b of SOME v => ~v
    | NONE => hag_impossible (hfu_specialize pins a) (hfu_specialize pins b)
End

Theorem hfu_false_sound:
  hfu_pins e pins /\ hfu_log e guards /\ hfu_false pins guards a b ==>
  rc_eval e a <> rc_eval e b
Proof
  Cases_on `hfu_guard pins guards a b` >> simp[hfu_false_def] >>
  metis_tac[hag_impossible_sound,hfu_specialize_sound,hfu_guard_sound]
QED

Definition hfu_terms_def:
  hfu_terms RNat = [] /\ hfu_terms (RGround r k) = [r;k]
End
Definition hfu_head_terms_def:
  hfu_head_terms HPInvalid = [] /\
  hfu_head_terms (HPRead A) = hfu_terms A /\
  hfu_head_terms (HPV A t) = t::hfu_terms A
End
Definition hfu_components_def:
  hfu_components h ds = hfu_head_terms h ++ FLAT (MAP (λ(x,y,z). [x;y;z]) ds)
End

Definition hfu_val_def:
  hfu_val pins t = case hfu_number pins t of NONE => 0 | SOME n => n
End
Definition hfu_addr_def:
  hfu_addr pins RNat = NONE /\
  hfu_addr pins (RGround r k) = SOME (hfu_val pins r,hfu_val pins k)
End
Definition hfu_fact_def:
  hfu_fact pins (r,k,v) = (hfu_val pins r,hfu_val pins k,hfu_val pins v)
End
Definition hfu_descriptor_def:
  hfu_descriptor pins HPInvalid ds = NONE /\
  hfu_descriptor pins (HPRead A) ds =
     SOME (RPOField (hfu_addr pins A),MAP (hfu_fact pins) ds) /\
  hfu_descriptor pins (HPV A t) ds =
     SOME (RPOResult (hfu_addr pins A) (hfu_val pins t),MAP (hfu_fact pins) ds)
End

(* Preserve ordering and remove duplicate demands only after specialization.
   At a concrete base cut, equal residues suffice even if two leaves carry
   different already-paid manifests. *)
Definition hfu_leaf_def:
  hfu_leaf base goal pins h ds <=>
    EVERY (λt. IS_SOME (hfu_number pins t)) (hfu_components h ds) /\
    hd_residue base (hp_pack (hfu_descriptor pins h ds)) = goal
End

Triviality hfu_val_sound:
  hfu_pins e pins /\ IS_SOME (hfu_number pins t) ==> hfu_val pins t = rc_eval e t
Proof Cases_on `hfu_number pins t` >> simp[hfu_val_def] >> metis_tac[hfu_number_sound]
QED

Triviality hfu_addr_sound:
  hfu_pins e pins /\ EVERY (λt. IS_SOME (hfu_number pins t)) (hfu_terms A) ==>
  hfu_addr pins A = hp_addr e A
Proof Cases_on `A` >> simp[hfu_terms_def,hp_addr_def,hfu_addr_def] >> metis_tac[hfu_val_sound]
QED

Triviality hfu_facts_sound:
  !ds. hfu_pins e pins /\ EVERY (λt. IS_SOME (hfu_number pins t))
      (FLAT (MAP (λ(x,y,z). [x;y;z]) ds)) ==>
  MAP (hfu_fact pins) ds = MAP (hp_fact e) ds
Proof
  Induct >> simp[] >> gen_tac >> PairCases_on `h` >>
  simp[hfu_fact_def,hp_fact_def] >> metis_tac[hfu_val_sound]
QED

Theorem hfu_leaf_sound:
  hfu_leaf base goal pins h ds /\ hfu_pins e pins ==>
  hd_residue base (hp_pack (hp_expose e h ds)) = goal
Proof
  Cases_on `h` >> simp[hfu_leaf_def,hfu_components_def,hfu_head_terms_def,
      hfu_descriptor_def,hp_expose_def] >> metis_tac[hfu_addr_sound,hfu_val_sound,hfu_facts_sound]
QED

(* Binary addresses start at one. Naming a child omits its sibling only
   if the checker proves the comparison has the indicated truth value.
   With neither child named the checker discharges both. *)
Definition hfu_tree_def:
  hfu_tree base goal choices i pins guards (HPLeaf h ds) = hfu_leaf base goal pins h ds /\
  hfu_tree base goal choices i pins guards (HPTest a b yes no) =
   ((if MEM (2*i+1) choices then hfu_false pins guards a b
     else hfu_tree base goal choices (2*i) (hfu_learn pins a b) ((T,a,b)::guards) yes) /\
    (if MEM (2*i) choices then hfu_guard pins guards a b = SOME T
     else hfu_tree base goal choices (2*i+1) pins ((F,a,b)::guards) no))
End

Triviality hfu_log_cons:
  hfu_log e ((v,a,b)::cs) <=>
    (v <=> rc_eval e a = rc_eval e b) /\ hfu_log e cs
Proof simp[hfu_log_def] >> metis_tac[PAIR_EQ]
QED

Theorem hfu_tree_sound:
  !t i pins guards. hfu_tree base goal choices i pins guards t /\
    hfu_pins e pins /\ hfu_log e guards ==>
    hd_residue base (hp_pack (hp_run e t)) = goal
Proof
  Induct >> simp[hfu_tree_def,hp_run_def] >- metis_tac[hfu_leaf_sound] >>
  rpt gen_tac >> Cases_on `rc_eval e r0 = rc_eval e r` >>
  Cases_on `MEM (2*i+1) choices` >> Cases_on `MEM (2*i) choices` >> simp[] >>
  rpt strip_tac >> metis_tac[hfu_false_sound,hfu_guard_sound,hfu_learn_sound,hfu_log_cons]
QED

Definition hfu_check_def:
  hfu_check arity G env p slots base cert <=>
    arity <= LENGTH cert /\ LENGTH G = LENGTH env /\ rp_check_code G p /\
    let t = hp_compile G env p slots;
        goal = hd_residue base (hp_pack (hp_run (rq_env (TAKE arity cert)) t))
    in hfu_tree base goal (DROP arity cert) 1 [] [] t
End

Theorem hfu_check_sound:
  hfu_check arity G env p slots base cert ==>
    hd_residue base (hp_pack (hp_run e (hp_compile G env p slots))) =
    hd_residue base (hp_pack (hp_run (rq_env (TAKE arity cert)) (hp_compile G env p slots)))
Proof
  simp[hfu_check_def,LET_THM] >> metis_tac[hfu_tree_sound,hfu_log_def,hfu_pins_def,MEM]
QED

Theorem hfu_check_gifts:
  hfu_check arity G env p slots base cert ==>
    rpo_at (gift ++ base) (hp_pack (hp_run e (hp_compile G env p slots))) =
    rpo_at gift (hd_residue base
      (hp_pack (hp_run (rq_env (TAKE arity cert)) (hp_compile G env p slots))))
Proof rewrite_tac[hd_donation] >> metis_tac[hfu_check_sound]
QED

Theorem hfu_native_screen:
  hfu_check arity G env p slots base cert ==>
  rpo_screen (REVERSE (MAP (rc_eval e) slots) ++ MAP (rc_eval e) env)
    (rp_inspect G (MAP (rc_eval e) env) p (MAP (rc_eval e) slots) (gift ++ base)) =
  rpo_at gift (hd_residue base
     (hp_pack (hp_run (rq_env (TAKE arity cert)) (hp_compile G env p slots))))
Proof rewrite_tac[GSYM hp_filling_at_cut] >> metis_tac[hfu_check_gifts]
QED
