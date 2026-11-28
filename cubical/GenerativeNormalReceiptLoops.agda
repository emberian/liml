{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalReceiptLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Path using (PathP≃Path; compPathlEquiv)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeNormalWarrants
import GenerativeAnnotationWarrants
import DependentInterfaceNormalization

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module Ann = GenerativeAnnotationWarrants.Model K T Answers using (at-world; module B)
  private module N = GenerativeNormalWarrants.Model K T Answers using (normal-agrees)
  module B = Ann.B using (worlds; family; authored; module I)
  private module Core = DependentInterfaceNormalization.Model K T using (module At)

  module At {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a) where
    private
      Ω = B.worlds s
      module O = Core.At Ω (B.family Ω A) using (Normal; Proof; normal-path)
    Normal = O.Normal
    E : L.Nf Γ a → Type ℓ
    E n = O.Proof (L.embed n)

    support : {n : L.Nf Γ a} (V : G.Valid s) (h : G.Has s A (L.embed n)) → E n
    support V h = fst (B.authored V h)
    saved : {n : L.Nf Γ a} (V : G.Valid s) (h : G.Has s A (L.embed n)) → Normal
    saved {n} V h = n , support {n} V h

    -- Source derivations choose one comparison over every equality of
    -- normal code. Pointwise agreement pays for it, even when the vats
    -- use different annotations and different proofs of telescope validity.
    canonical : {n m : L.Nf Γ a} (p : n ≡ m) (V X : G.Valid s)
      (h : G.Has s A (L.embed n)) (k : G.Has s A (L.embed m)) →
      PathP (λ i → E (p i)) (support {n} V h) (support {m} X k)
    canonical {n} p V X h = J
      (λ m q → (k : G.Has s A (L.embed m)) → PathP (λ i → E (q i)) (support {n} V h) (support {m} X k))
      (λ k i γ → Ann.at-world {h = h} {k = k} V X (N.normal-agrees n h k) γ i) p

    -- Every other comparison differs from this one by exactly a loop
    -- of the receiver's actual evidence, independently at each world.
    -- The first projection records the original code path verbatim.
    compare : {n m : L.Nf Γ a} (V X : G.Valid s)
      (h : G.Has s A (L.embed n)) (k : G.Has s A (L.embed m)) →
      (saved {n} V h ≡ saved {m} X k) ≃ ((n ≡ m) × ((γ : B.I.World Ω) → support {m} X k γ ≡ support {m} X k γ))
    compare {n} {m} V X h k = invEquiv (O.normal-path (saved {n} V h) (saved {m} X k))
      ∙ₑ Σ-cong-equiv-snd λ p → PathP≃Path (λ i → E (p i)) (support {n} V h) (support {m} X k)
        ∙ₑ compPathlEquiv (sym (fromPathP (canonical p V X h k)))
        ∙ₑ invEquiv funExtEquiv

