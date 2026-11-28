{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceGeneratedConversion where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Path using (Square≃doubleComp)
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
import DependentInterfaceNormalization
import PureLambdaFullCoherence
import PureLambdaNormal as L
import PureLambdaSoundness as S
import PureLambdaStability as T
import PureLambdaStructure as St

module Model {ℓ} (Key Ticket : Type ℓ) where
  module N = DependentInterfaceNormalization.Model Key Ticket
  module I = N.I
  module D = N.D
  module Cnv = PureLambdaFullCoherence.Model Key Ticket

  identity-value : ∀ {Γ a} {Ω : I.Context Γ} (t : L.Term Γ a) (γ : I.World Ω) →
    I.value-sub (I.identity {Ω = Ω}) t γ ≡ cong (λ u → D.eval u (I.env Ω γ)) (St.subst-id t)
  identity-value {a = a} {Ω} t γ = sym (rUnit _) ∙ cong (cong fst) (Cnv.graphSet _ _ _ _ chart from-term)
    where
    δ = I.env Ω γ
    chart : Cnv.graphedTerm (L.substT L.idS t) δ ≡ Cnv.graphedTerm t δ
    chart j = D.substitution L.idS t δ j , Cnv.reify a (Cnv.G.sub⁺ L.idS t (Cnv.context δ) j)
    from-term = cong (λ u → Cnv.graphedTerm u δ) (St.subst-id t)

  -- The denotation of every written generator fits the normalization square,
  -- even with higher-order free variables and proof-relevant semantic values.
  module At {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) where
    module O = N.At Ω A
    open O
    square : (x y : Raw) (e : fst x L.≈ fst y) → ConversionSquare x y e
    square x y e γ = Cnv.normalization-square e (I.env Ω γ)

    route : (x y : Raw) (e : fst x L.≈ fst y) (γ : I.World Ω) →
      D.sound e (I.env Ω γ) ≡ canonical-route x y e γ
    route x y e γ = sym (fst (Square≃doubleComp _ _ _ _) (λ i j → square x y e γ (~ i) j))

    fixes : (x y : Raw) (e : fst x L.≈ fst y) → Fixed x y e
    fixes x y e γ = cong (λ p → subst (A γ) p (snd x γ))
      (cong (_∙ sym (canonical-route x y e γ)) (route x y e γ) ∙ rCancel _) ∙ substRefl {B = A γ} (snd x γ)

    over-equivalence : (x y : Raw) (e : fst x L.≈ fst y) →
      Over x y e ≃ (normalize x ≡ normalize y)
    over-equivalence x y e = coherent-over x y e (square x y e)

    preserves : {x y : Raw} → Compatible x y → normalize x ≡ normalize y
    preserves {x} {y} (e , h) = fst (over-equivalence x y e) h

    reflects : {x y : Raw} → normalize x ≡ normalize y → Compatible x y
    reflects {x} {y} eq = e , fst (invEquiv (over-equivalence x y e)) eq
      where e = S.readback-complete (fst x) (fst y) (cong fst eq)

    stable : (x : Normal) → normalize (emit x) ≡ x
    stable (n , h) = assemble-along p (sym (observes (L.embed n , h))) track
      where
      p = T.normal-stable n
      track : ∀ γ → sym (D.normalization (L.embed n) (I.env Ω γ)) ≡
        cong (λ z → D.eval (L.embed z) (I.env Ω γ)) p
      track γ = cong (cong fst) (Cnv.graphSet _ _ _ _
        (sym (Cnv.graphedSound (S.normalizes (L.embed n)) δ))
        (cong (λ z → Cnv.graphedTerm (L.embed z) δ) p))
        where δ = I.env Ω γ

    raw-id : (x : Raw) → I.substitute {A = A} I.identity x ≡ x
    raw-id (t , h) i = p i , λ γ → lifted γ i
      where
      p = St.subst-id t
      lifted : ∀ γ → PathP (λ j → A γ (D.eval (p j) (I.env Ω γ)))
        (snd (I.substitute {A = A} I.identity (t , h)) γ) (h γ)
      lifted γ = subst (λ r → PathP (λ j → A γ (r j)) (snd (I.substitute {A = A} I.identity (t , h)) γ) (h γ))
        (identity-value {Ω = Ω} t γ)
        (λ j → subst-filler (A γ) (sym (I.value-sub (I.identity {Ω = Ω}) t γ)) (h γ) (~ j))

    normal-id : (x : Normal) → normalize (I.substitute {A = A} I.identity (emit x)) ≡ x
    normal-id x = cong normalize (raw-id (emit x)) ∙ stable x

