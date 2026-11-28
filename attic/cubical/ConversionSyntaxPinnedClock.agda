{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxPinnedClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥*; rec*)
open import Cubical.Data.Int using (ℤ)
import Cubical.HITs.S1.Base as Circle
import ReflectedRelationBase as B
import ReflectedWinding
import ConversionSyntaxReflected as C

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  module At {m} (G : O.Ground m) where
    module R = C.Source.Run Atom Edge G
    module P = R.L.P
    open O.Ground G using (World)

    -- A destination-fixed observer gets the path binding the reported
    -- destination to its requested target. Moving that path is observable.
    Anchor : ∀ {x} → World → R.Op x → Type m
    Anchor y (R.query _ _) = ⊥*
    Anchor y (R.travel z _) = z ≡ y

    Pinned : World → World → Type m
    Pinned x y = Σ[ o ∈ R.Op x ] Anchor y o

    pin : ∀ {x y} → x ≡ y → Pinned x y
    pin p = R.travel _ p , refl

    follow : ∀ {x y} → Pinned x y → x ≡ y
    follow (R.query tag o , impossible) = rec* impossible
    follow (R.travel z p , h) = p ∙ h

    recover : ∀ {x y} (o : Pinned x y) → pin (follow o) ≡ o
    recover (R.query tag q , v) = rec* v
    recover (R.travel z p , h) =
      J (λ y h → pin (p ∙ h) ≡ (R.travel z p , h)) (cong pin (sym (rUnit p))) h

    clock-paths : (x y : World) → Pinned x y ≃ (x ≡ y)
    clock-paths x y = isoToEquiv (iso follow pin (λ p → sym (rUnit p)) recover)

    -- When only the free destination is returned from a crossing, path
    -- induction compares every single journey with the stationary one.
    single : ∀ {x y} → x ≡ y → P.Program (λ _ → Lift {j = m} Bool) x
    single p = P.call (R.travel _ p) (λ _ → P.ret (lift true))

    loose : ∀ {x y} (p : x ≡ y) → single p ≡ single {x} refl
    loose {x} = J (λ y p → single p ≡ single {x} refl) refl

module CircleResident where
  module O = B.Over Unit (λ _ _ → Unit)
  clock : O.Ground ℓ-zero
  clock = record { World = Circle.S¹ ; Ticket = Circle.helix ; policy = λ _ q → q
                 ; point = λ _ → Circle.base ; edge = λ _ _ _ → Circle.loop }
  module N = Over.At Unit (λ _ _ → Unit) clock
  module R = C.Source Unit (λ _ _ → Unit)
  module S = R.O.S
  module W = ReflectedWinding.Closed
  K = S.atom {S.empty} tt

  resident : ℤ → R.Code S.empty K (S.bool _)
  resident n = R.cross K (W.replay n) (R.returnᶜ (S.inst (S.bit true) (S.plug K)))

  unpinned : (n k : ℤ) → R.Run.run clock (resident n) tt* ≡ R.Run.run clock (resident k) tt*
  unpinned n k = N.loose (cong W.observe (W.replay n)) ∙ sym (N.loose (cong W.observe (W.replay k)))

  named : ℤ → N.Pinned Circle.base Circle.base
  named n = N.pin (cong W.observe (W.replay n))

  count : (n : ℤ) → Circle.winding (N.follow (named n)) ≡ n
  count n = cong Circle.winding (sym (rUnit (cong W.observe (W.replay n)))) ∙ W.count-replay n

  pinned : (n k : ℤ) → named n ≡ named k → n ≡ k
  pinned n k h = sym (count n) ∙ cong (λ o → Circle.winding (N.follow o)) h ∙ count k
