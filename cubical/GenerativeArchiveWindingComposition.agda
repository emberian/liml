{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeArchiveWindingComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit; rUnit)
open import Cubical.Foundations.Path using (compPathlEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeArchiveTransport

private
  slide : ∀ {ℓ} {Y : Type ℓ} {x y : Y} (q : x ≡ y) (a : x ≡ x) →
    a ∙ q ≡ q ∙ subst (λ w → w ≡ w) q a
  slide {x = x} q a = J (λ y q → a ∙ q ≡ q ∙ subst (λ w → w ≡ w) q a)
    (sym (rUnit a) ∙ lUnit a ∙ cong (refl ∙_) (sym (substRefl {B = λ w → w ≡ w} a))) q

  join : ∀ {ℓ} {Y : Type ℓ} {x y z : Y} (p : x ≡ y) (q : y ≡ z) (a : y ≡ y) (b : z ≡ z) →
    (p ∙ a) ∙ (q ∙ b) ≡ (p ∙ q) ∙ (subst (λ w → w ≡ w) q a ∙ b)
  join p q a b = assoc (p ∙ a) q b
    ∙ cong (_∙ b) (sym (assoc p a q))
    ∙ cong (λ j → (p ∙ j) ∙ b) (slide q a)
    ∙ cong (_∙ b) (assoc p q (subst (λ w → w ≡ w) q a))
    ∙ sym (assoc (p ∙ q) (subst (λ w → w ≡ w) q a) b)

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module A = GenerativeArchiveTransport.Model K T Answers using (module At)
  module At {Γ a} (s : G.Tel Γ) (Y : G.Ty Γ a) (recv : G.Valid s) (formed : G.Form s Y) where
    open A.At s Y recv formed using (Origin; image; along; fusion)
    open Origin using (term)

    Winding : Origin → Type ℓ
    Winding z = image z ≡ image z

    -- Choosing a βη edit fixes the canonical comparison. Appending the
    -- receiver's winding parametrizes the entire ambient path space.
    trace : (x y : Origin) (e : term x L.≈ term y) → Winding y ≃ (image x ≡ image y)
    trace x y e = compPathlEquiv (along x y e)

    carry : (y z : Origin) (d : term y L.≈ term z) → Winding y → Winding z
    carry y z d = subst (λ t → t ≡ t) (along y z d)

    -- Two recorded histories compose by carrying the first winding
    -- through the second recheck, then appending the second winding.
    compose : (x y z : Origin) (e : term x L.≈ term y) (d : term y L.≈ term z)
      (a : Winding y) (b : Winding z) →
      fst (trace x y e) a ∙ fst (trace y z d) b ≡ fst (trace x z (L.eq-trans e d)) (carry y z d a ∙ b)
    compose x y z e d a b = join (along x y e) (along y z d) a b
      ∙ cong (_∙ (carry y z d a ∙ b)) (sym (fusion x y z e d))

