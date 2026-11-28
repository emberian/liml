{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerStaging where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; invEquiv; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst; Σ-cong-equiv-fst; Σ-cong-equiv-snd)
import ResidentProtocol as RP
import ResidentHandler as RH
import HandlerReconstruction as HR

private
  -- A composite fiber remembers which middle receipt was reconstructed and
  -- both identifications. Contract only the choice of that identified copy.
  factor : ∀ {a b c} {A : Type a} {B : Type b} {C : Type c}
    (f : B → C) (g : A → B) (z : C) →
    fiber (λ x → f (g x)) z ≃ (Σ[ v ∈ fiber f z ] fiber g (v .fst))
  factor {A = A} f g z =
    Σ-cong-equiv-snd (λ x → invEquiv (Σ-contractFst {B = λ v → f (v .fst) ≡ z}
                                      (isContrSingl (g x))))
    ∙ₑ reorder
    where
    reorder : (Σ[ x ∈ A ] Σ[ v ∈ singl (g x) ] f (v .fst) ≡ z) ≃ _
    reorder = isoToEquiv (iso
      (λ { (x , (y , q) , p) → (y , p) , x , q })
      (λ { ((y , p) , x , q) → x , (y , q) , p })
      (λ _ → refl) (λ _ → refl))

module Through {w c r v d u j f n e e′ : Level}
  (S : RP.Signature w c r) (T : RP.Signature v d u) (V : RP.Signature j f n)
  (H : RH.Between.Handler S T e) (K : RH.Between.Handler T V e′) where
  private
    module L = RP.Protocol S
    module M = RP.Protocol T
    module R = RP.Protocol V
    module ST = RH.Between.Using S T H
    module TV = RH.Between.Using T V K
    module First = HR.Between S T H
    module Second = HR.Between T V K
    module Composite = RH.Compose S T V H K

  module At {a : Level} {x y z} {A : L.World → Type a}
            (p : L.Program A x) (h : ST.State x y) (k : TV.State y z) where
    intermediate : M.Program (ST.Output A) y
    intermediate = ST.run p h
    staged : R.Program (TV.Output (ST.Output A)) z
    staged = TV.run intermediate k

    decode : R.Play staged → L.Play p
    decode δ = First.decode p h (Second.decode intermediate k δ)

    -- The terminal vat must realize the *specific intermediate dialogue*
    -- selected by the first repair, including its internal low-level calls.
    middle : (ρ : L.Play p) → First.Repairs p h ρ → M.Play intermediate
    middle ρ hs = invEq (First.exact p h ρ) hs .fst

    Obligations : L.Play p → Type _
    Obligations ρ = Σ[ hs ∈ First.Repairs p h ρ ] Second.Repairs intermediate k (middle ρ hs)

    exact : (ρ : L.Play p) → fiber decode ρ ≃ Obligations ρ
    exact ρ = factor (First.decode p h) (Second.decode intermediate k) ρ
      ∙ₑ Σ-cong-equiv-snd (λ v → Second.exact intermediate k (v .fst))
      ∙ₑ invEquiv (Σ-cong-equiv-fst {B = λ v → Second.Repairs intermediate k (v .fst)}
                                    (invEquiv (First.exact p h ρ)))

    -- The fused implementation returns its terminal worlds and states in
    -- the staged order, so the fusion law relates programs at one result type.
    fused : R.Program (TV.Output (ST.Output A)) z
    fused = Composite.Both.runWith p (y , h , k)
      (λ x z (y , s , t) value → R.ret (y , t , x , s , value))

    fused-staged : fused ≡ staged
    fused-staged = Composite.fusion p h k (λ x _ s value → M.ret (x , s , value))
                                          (λ y _ t value → R.ret (y , t , value))

    replay : R.Play fused ≃ R.Play staged
    replay = pathToEquiv (cong R.Play fused-staged)

    fused-exact : (ρ : L.Play p) → fiber (λ σ → decode (replay .fst σ)) ρ ≃ Obligations ρ
    fused-exact ρ = Σ-cong-equiv-fst {B = λ σ → decode σ ≡ ρ} replay ∙ₑ exact ρ

    -- The dependent observation can use both the terminal cut and the two
    -- private state witnesses returned by the actual implementation.
    outcome : ∀ {m} {B : R.World → Type m} {z} (t : R.Program B z) → R.Play t → Σ R.World B
    outcome t σ = R.end t σ , R.value t σ

    replay-outcome : (σ : R.Play fused) → outcome fused σ ≡ outcome staged (replay .fst σ)
    replay-outcome σ i = outcome (fused-staged i) (subst-filler R.Play fused-staged σ i)

    -- A receipt-indexed certificate can be carried along the same path.
    claim : ∀ {l} (Q : Σ R.World (TV.Output (ST.Output A)) → Type l)
      (σ : R.Play fused) → Q (outcome fused σ) ≃ Q (outcome staged (replay .fst σ))
    claim Q σ = pathToEquiv (cong Q (replay-outcome σ))
