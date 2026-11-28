{-# OPTIONS --cubical --safe --guardedness #-}
module PortBranchSeam where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Maybe.Properties using (just-inj)
import ResidentLanguage
import TwoPort as Ports
import TypedHandoff as H

private
  module P = ResidentLanguage.Machine.P Ports.TwoPort H.Address (λ _ q → q) using (Program; ret; call)
  Program = P.Program H.Address
  x = Ports.standard

  -- A naturally indexed observation of an arbitrary residual program.
  -- The pure result can be inspected without choosing any further replies.
  immediate : (k : Ports.TwoPort) → Program k → Maybe (H.Address k)
  immediate k (P.ret v) = just v
  immediate k (P.call _ _) = nothing

module Echo (old : H.Address x → Program x) (runs : (v : H.Address x) → old v ≡ P.ret v) where
  private
    move : PathP (λ i → H.Address (Ports.swap i)) (lift true) (lift false)
    move i = lift (toPathP {A = λ i → Ports.Address (Ports.swap i)} Ports.port₁ i)

  -- The resident rotates the stop-world at the merge. Its reply changes
  -- from true to false in the same path as the type of the return program.
  moving : PathP (λ i → Program (Ports.swap i)) (old (lift true)) (old (lift false))
  moving = subst2 (PathP (λ i → Program (Ports.swap i))) (sym (runs (lift true))) (sym (runs (lift false)))
    (λ i → P.ret (move i))

  -- A total-space seam which holds its stop-world fixed would identify
  -- the observed outputs at that cut.
  pinned : (p : Path (Σ Ports.TwoPort Program) (x , old (lift true)) (x , old (lift false))) →
    cong fst p ≡ refl → ⊥
  pinned p fixed = true≢false (cong lower (just-inj (lift true) (lift false)
    (cong (immediate x) (sym (runs (lift true)) ∙ flat ∙ runs (lift false)))))
    where
    flat : old (lift true) ≡ old (lift false)
    flat = subst (λ q → PathP (λ i → Program (q i)) (old (lift true)) (old (lift false))) fixed
      (λ i → snd (p i))
