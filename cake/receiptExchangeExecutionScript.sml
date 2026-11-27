Theory receiptExchangeExecution
Ancestors
  receiptExchange receiptPosition vatWire witnessScope commonWitness witnessBinding

(* Replay and reading a coherent snapshot belong to the custodian. These
   two packets implement the finite admission tests used by bx_enabled.
   Command 11 is the standalone native grant/version/ready decision, also
   used inside command 12 after gathering its ordinary demand evidence. *)
Definition bx_wire_claim_def:
  bx_wire_claim replay current j <=>
    replay j ∧ bx_picks j ∧
    vat_wire (common_packet j.candidate (scope_words j.scope j.cases)
                (scope_words (FST (current j)) (SND (current j))) (SND (current j))) = [1;0]
End

Theorem bx_checked_leaf_is_native:
  bx_wire_claim r c j <=> bx_claim r c j
Proof
  simp[bx_wire_claim_def,bx_claim_def,wire_common_witness,common_decision_exact,
       scope_words_injective] >> metis_tac[]
QED

Definition bx_wire_enabled_def:
  bx_wire_enabled r c (g:num -> num # num # num # num # bool)
                  (store:num -> num # num) j <=>
    let (w,a,k,e,active) = g j.object_key in
     EVERY (λkv. SND (store (FST kv)) = SND kv) j.observations ∧
     vat_wire [11; j.issuing_world; j.writer; j.object_key; j.grant_epoch;
               w;a;k;e; if active then 1 else 0;
               j.expected_version; FST (store j.object_key);
               if bx_wire_claim r c j then 1 else 0] = [1;0]
End

Definition bx_grants_def:
  bx_grants g k = let (w,a,k',e,active) = g k in ([w;a;k';e],active)
End

Theorem bx_admission_packets_exact:
  bx_wire_enabled r c g s j <=> bx_enabled r c (bx_grants g) s j
Proof
  Cases_on `g j.object_key` >> PairCases_on `r'` >>
  simp[bx_wire_enabled_def,bx_enabled_def,bx_grants_def,wire_regraft,
       bx_checked_leaf_is_native]
QED

Theorem bx_packet_independence:
  bx_independent a b ==>
    bx_wire_enabled r c g (bx_store a s) b = bx_wire_enabled r c g s b
Proof
  simp[bx_admission_packets_exact,bx_independent_def,bx_read_stable]
QED

(* The schedule interpreter consults the two packet gates at each step.
   The option records precisely the success or rejection of the full run. *)
Definition bx_packet_run_def:
  bx_packet_run r c g s [] = SOME (s,[]) ∧
  bx_packet_run r c g s (j::jobs) =
    if bx_wire_enabled r c g s j then
      OPTION_MAP (λ(t,rs). (t,bx_receipt s j::rs))
        (bx_packet_run r c g (bx_store j s) jobs)
    else NONE
End

Theorem bx_packet_run_refines:
  !s. bx_packet_run r c g s jobs = bx_run r c (bx_grants g) s jobs
Proof
  Induct_on `jobs` >> simp[bx_packet_run_def,bx_run_def,bx_admission_packets_exact]
QED

Theorem bx_packet_route_exact:
  bx_legal jobs ns ==>
  bx_packet_run r c g s (bx_reorder ns jobs) =
    OPTION_MAP (λ(t,rs). (t,bx_reorder ns rs)) (bx_packet_run r c g s jobs)
Proof
  simp[bx_packet_run_refines,bx_route_exact]
QED

(* A suspended expression can address several positions in the receipt word,
   use those values in conditionals, and mix them with ordinary custody
   reads. Its variable addresses themselves are residualized along the route. *)
Definition bx_rebind_def:
  bx_rebind f (ClosedExpr e) = ClosedExpr e ∧
  bx_rebind f (WitnessVar i) = WitnessVar (f i) ∧
  bx_rebind f (WitnessAdd x y) = WitnessAdd (bx_rebind f x) (bx_rebind f y) ∧
  bx_rebind f (WitnessEqual x y) = WitnessEqual (bx_rebind f x) (bx_rebind f y) ∧
  bx_rebind f (WitnessSelect x y z) =
    WitnessSelect (bx_rebind f x) (bx_rebind f y) (bx_rebind f z)
End

Theorem bx_rebind_meaning:
  (!i. lookup' (f i) = lookup i) ==>
  run_bound rows lookup' (bx_rebind f e) = run_bound rows lookup e
Proof
  simp[witness_lowering_correct] >> strip_tac >> Induct_on `e` >>
  simp[bx_rebind_def,denote_witness_def]
QED

Definition bx_binding_def:
  bx_binding inspect rs i = if i < LENGTH rs then inspect (EL i rs) else NONE
End

Theorem bx_resident_continuation_route:
  bx_legal jobs ns ∧ bx_packet_run r c g s jobs = SOME(final,rs) ==>
  bx_packet_run r c g s (bx_reorder ns jobs) = SOME(final,bx_reorder ns rs) ∧
  run_bound rows (bx_binding inspect (bx_reorder ns rs)) (bx_rebind (bx_forward ns) e) =
  run_bound rows (bx_binding inspect rs) e
Proof
  strip_tac >> conj_tac >- simp[bx_packet_route_exact] >>
  `LENGTH jobs = LENGTH rs`
     by metis_tac[bx_packet_run_refines,bx_run_typed,listTheory.LIST_REL_LENGTH] >>
  `bx_allowed (LENGTH rs) ns` by metis_tac[bx_legal_bounded] >>
  irule bx_rebind_meaning >> gen_tac >>
  `bx_forward ns i < LENGTH rs <=> i < LENGTH rs` by metis_tac[bx_route_bounds] >>
  Cases_on `i < LENGTH rs` >> simp[bx_binding_def,bx_route_lookup]
QED

val _ = List.app (fn (n,th) => if null (hyp th) then () else raise Fail n)
  (DB.thms "receiptExchangeExecution");
