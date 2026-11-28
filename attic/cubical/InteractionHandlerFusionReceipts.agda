{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandlerFusionReceipts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEquiv; invEq; retEq; fiber)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
import ResidentProtocol as RP
import ResidentHandler as H
import HandlerReconstruction as Reconstruction
import InteractionHandler as A
import InteractionHandlerFusion as Fusion
import InteractionMachine as I
open RP.Signature
open A.Adapter

module Bind {ℓ} (S : RP.Signature ℓ ℓ ℓ) where
  module P = RP.Protocol S

  outcome : ∀ {a s} {X : World S → Type a} (p : P.Program X s) → P.Play p → Σ (World S) X
  outcome p h = P.end p h , P.value p h

  split-outcome : ∀ {a b s} {X : World S → Type a} {Y : World S → Type b}
    (p : P.Program X s) (k : (t : World S) → X t → P.Program Y t) (τ : P.Play (P.bind p k)) →
    let γ , δ = P.split-play k p τ in outcome (P.bind p k) τ ≡ outcome (k (P.end p γ) (P.value p γ)) δ
  split-outcome (P.ret _) k τ = refl
  split-outcome (P.call o f) k (v , τ) = split-outcome (f v) k τ

-- A pure dependent callback can rearrange the answer and memory, but adds
-- no events to the target play. Retain the reached worlds in its value law.
module Pure {ℓ} {T V : RP.Signature ℓ ℓ ℓ} (R : A.Adapter T V) where
  private module M = RP.Protocol T
  private module N = RP.Protocol V
  module K = H.Between.Using T V (finite R)
  module Archive = Reconstruction.Between T V (finite R)
  module End = Bind V

  module Callback {a b} {X : World T → Type a} {Y : World V → Type b}
    (emit : (t : World T) (z : World V) → Memory R t z → X t → Y z) where
    run : ∀ {t z} → M.Program X t → Memory R t z → N.Program Y z
    run p k = K.runWith p k (λ t z w v → N.ret (emit t z w v))

    group : ∀ {t z} (p : M.Program X t) (k : Memory R t z) → N.Play (run p k) ≃ Archive.Steps p k
    group (M.ret _) k = idEquiv _
    group (M.call o f) k = N.sequence-equiv _ (K.interpret k o) ∙ₑ
      Σ-cong-equiv-snd (λ γ → let v , k′ = N.value (K.interpret k o) γ in group (f v) k′)

    checked : ∀ {t z} (p : M.Program X t) (k : Memory R t z) (τ : N.Play (run p k)) → let
      steps = group p k .fst τ
      δ = Archive.history p k steps
      z′ , k′ = Archive.final p k steps
      in End.outcome (run p k) τ ≡ (z′ , emit (M.end p δ) z′ k′ (M.value p δ))
    checked (M.ret _) k τ = refl
    checked (M.call o f) k τ = End.split-outcome (K.interpret k o) more τ ∙ checked (f v) k′ tail
      where
      more = λ _ (v , k′) → run (f v) k′
      γ = fst (N.split-play more (K.interpret k o) τ)
      tail = snd (N.split-play more (K.interpret k o) τ)
      v = fst (N.value (K.interpret k o) γ)
      k′ = snd (N.value (K.interpret k o) γ)

  module Middle {a} {X : World T → Type a} {t z} (p : M.Program X t) (k : Memory R t z) where
    history = Archive.history p k

    lifts : (δ : M.Play p) → fiber history δ ≃ Archive.Repairs p k δ
    lifts δ = invEquiv (Σ-cong-equiv-fst {B = λ steps → history steps ≡ δ} (Archive.group p k))
      ∙ₑ Archive.exact p k δ

    Selected = Σ[ δ ∈ M.Play p ] Archive.Repairs p k δ

    reported : Archive.Steps p k ≃ Selected
    reported = identify ∙ₑ Σ-cong-equiv-snd lifts
      where
      identify : Archive.Steps p k ≃ (Σ[ δ ∈ M.Play p ] fiber history δ)
      identify = isoToEquiv (iso (λ s → history s , s , refl) (λ r → fst (snd r))
        (λ { (δ , s , h) i → h i , s , λ j → h (i ∧ j) }) (λ _ → refl))

    Station : M.Play p → Type ℓ
    Station δ = Σ[ z′ ∈ World V ] Memory R (M.end p δ) z′

    from-origin : (δ : M.Play p) → fiber history δ → Station δ
    from-origin δ (steps , h) = subst Station h (Archive.final p k steps)

    station : (r : Selected) → Station (fst r)
    station (δ , repair) = from-origin δ (invEq (lifts δ) repair)

    station-law : (steps : Archive.Steps p k) → station (reported .fst steps) ≡ Archive.final p k steps
    station-law steps = cong (from-origin δ) (retEq (lifts δ) (steps , refl))
      ∙ substRefl {B = Station} (Archive.final p k steps)
      where δ = history steps

module At {ℓ} {S T V : RP.Signature ℓ ℓ ℓ} (L : A.Adapter S T) (R : A.Adapter T V) where
  private module M = RP.Protocol T
  private module N = RP.Protocol V
  module F = Fusion.Compose L R
  module G = Pure R

  module Occurrence {s t z} (h : Memory L s t) (k : Memory R t z) (o : Command S s)
    (u : Answer V z (expose F.fused (t , h , k) o)) where
    primary = resolve R k (expose L h o) u
    program = resolve F.fused (t , h , k) o u
    after : (t′ : World T) (z′ : World V) → Memory R t′ z′ → Reply L s o t′ → Reply F.fused s o z′
    after t′ _ k′ (a , h′) = a , t′ , h′ , k′

    module K = G.Callback after

    branch : (γ : N.Play primary) → M.Program (Reply L s o)
      (next T t (expose L h o) (fst (N.value primary γ)))
    branch γ = resolve L h o (fst (N.value primary γ))

    -- The selected primary receipt supplies the precise world and memory
    -- that implement the rest of the middle repair.
    module Branch (γ : N.Play primary) = G.Middle (branch γ) (snd (N.value primary γ))
    Detail = Σ[ γ ∈ N.Play primary ] Branch.Selected γ

    handoff : (z′ : World V) → Reply R t (expose L h o) z′ → N.Program (Reply F.fused s o) z′
    handoff _ (v , k′) = K.run (resolve L h o v) k′

    report : N.Play program ≃ Detail
    report = N.sequence-equiv handoff primary ∙ₑ Σ-cong-equiv-snd
      (λ γ → K.group (branch γ) (snd (N.value primary γ)) ∙ₑ Branch.reported γ)

    resumed : Detail → Σ (World V) (Reply F.fused s o)
    resumed (γ , δ , repairs) = let
      z′ , k′ = Branch.station γ (δ , repairs)
      p = branch γ
      a , h′ = M.value p δ
      in z′ , a , M.end p δ , h′ , k′

    verified : (τ : N.Play program) → G.End.outcome program τ ≡ resumed (report .fst τ)
    verified τ = G.End.split-outcome primary handoff τ ∙ K.checked p k′ tail
      ∙ cong deliver (sym (Branch.station-law γ steps))
      where
      γ = fst (N.split-play handoff primary τ)
      tail = snd (N.split-play handoff primary τ)
      p = branch γ
      k′ = snd (N.value primary γ)
      steps = K.group p k′ .fst tail
      δ = G.Archive.history p k′ steps
      deliver : Branch.Station γ δ → Σ (World V) (Reply F.fused s o)
      deliver (z′ , k″) = z′ , after (M.end p δ) z′ k″ (M.value p δ)

    answer : Detail → Answer S s o
    answer (γ , δ , _) = fst (M.value (branch γ) δ)

    fixed-answer : (a : Answer S s o) →
      fiber (λ τ → fst (N.value program τ)) a ≃ fiber answer a
    fixed-answer a = Σ-cong-equiv-snd (λ τ →
      compPathlEquiv (sym (cong (λ r → fst (snd r)) (verified τ))))
      ∙ₑ Σ-cong-equiv-fst {B = λ z → answer z ≡ a} report

    -- Pin the full handoff, including the source and target stations.
    -- Its equality is to the requested proof data in both presentations.
    fixed-outcome : (r : Σ (World V) (Reply F.fused s o)) →
      fiber (G.End.outcome program) r ≃ fiber resumed r
    fixed-outcome r = Σ-cong-equiv-snd (λ τ → compPathlEquiv (sym (verified τ)))
      ∙ₑ Σ-cong-equiv-fst {B = λ z → resumed z ≡ r} report

  -- Delimit exactly the initial external reply and the finite callback it
  -- triggered. The next resident consumes the source answer selected by
  -- that callback, at the pair of stations recovered from its actual play.
  module Callback {s t z} (m : I.Live S s) (h : Memory L s t) (k : Memory R t z)
    (u : Answer V z (expose F.fused (t , h , k) (I.offer m))) where
    module O = Occurrence h k (I.offer m) u
    module Solver = F.Both.Resolve m (t , h , k) u

    physical : N.Play O.program → I.Cuts.Prefix (F.Both.mount m (t , h , k))
    physical τ = I.Cuts.event u (Solver.receipt τ)

    install : Σ (World V) (Reply F.fused s (I.offer m)) → Σ (World V) (I.Live V)
    install (z′ , a , stations) = z′ , F.Both.mount (I.react m a) stations

    finish : (τ : N.Play O.program) → let frame = physical τ in
      (I.Cuts.cut frame , I.Cuts.resume frame) ≡ install (O.resumed (O.report .fst τ))
    finish τ = Solver.repaired τ ∙ cong install (O.verified τ)
