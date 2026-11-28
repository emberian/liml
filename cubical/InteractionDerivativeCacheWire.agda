{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionDerivativeCacheWire where

open import Cubical.Foundations.Prelude
import InteractionDerivative as D
import InteractionDerivativeCache as K
open import InteractionDerivativeWire using (port; observe)
import InteractionMachine as I

module Through {ℓ c} {A B : D.Edits ℓ ℓ} {f : D.State A → D.State B}
               (M : K.Machine A B f c) {O : Type ℓ} where
  module Outer = I.Cuts {S = port A O}
  module Inner = I.Cuts {S = port B O}
  private module Entry = I.Through {S = port B O} {T = port A O}

  -- Move the entire certified delivery into the displayed state's fiber.
  -- This keeps the cache step's chosen endpoint path along with its delta.
  delivery : ∀ {x y} → K.Cache M x → y ≡ f x → (u : D.Delta A x) → D.Edge B y (f (D.apply A x u))
  delivery {x} k p u = subst (λ z → D.Edge B z (f (D.apply A x u))) (sym p)
    (fst result , fst (snd result))
    where result = K.step M x k u

  private
    updated : ∀ {x} → K.Cache M x → (u : D.Delta A x) → K.Cache M (D.apply A x u)
    updated {x} k u = snd (snd (K.step M x k u))

  resident : ∀ {x y} → K.Cache M x → y ≡ f x → I.Wire (port B O) (port A O) y x
  I.publish (resident k p) o = o
  I.route (resident {x} k p) o u = fst (delivery {x} k p u)
  I.rewire (resident {x} k p) o u = resident (updated {x} k u) (snd (delivery {x} k p u))

  first-delivery : ∀ {x} (k : K.Cache M x) (u : D.Delta A x) →
    delivery {x} k refl u ≡ (fst (K.step M x k u) , fst (snd (K.step M x k u)))
  first-delivery {x} k u = substRefl {B = λ z → D.Edge B z (f (D.apply A x u))} _

  correct : ∀ (read : D.State B → O) {x y} (k : K.Cache M x) (p : y ≡ f x) →
    I.attach (resident k p) (observe B read y) ≡ observe A (λ t → read (f t)) x
  I.offer (correct read k p i) = read (p i)
  I.react (correct read {x} k p i) u = correct read (updated {x} k u) (snd (delivery {x} k p u)) i

  -- These are actual event prefixes of the attached resident. The inner
  -- display can retain its own history or choose each next offer privately.
  module _ {x y} (k : K.Cache M x) (p : y ≡ f x) (display : I.Live (port B O) y) where
    Prefix = Outer.Prefix (I.attach (resident {x} k p) display)

  saved : ∀ {x y} (k : K.Cache M x) (p : y ≡ f x) (m : I.Live (port B O) y)
    (h : Prefix k p m) → K.Cache M (Outer.cut h)
  saved k p m Outer.here = k
  saved {x} k p m (Outer.event u h) = saved (updated {x} k u) (snd edge) (I.react m (fst edge)) h
    where edge = delivery {x} k p u

  edits : ∀ {x y} (k : K.Cache M x) (p : y ≡ f x) (m : I.Live (port B O) y)
    (h : Prefix k p m) → D.Trace A x (Outer.cut h)
  edits k p m Outer.here = D.done
  edits {x} k p m (Outer.event u h) =
    D.step (u , refl) (edits (updated {x} k u) (snd edge) (I.react m (fst edge)) h)
    where edge = delivery {x} k p u

  saved-run : ∀ {x y} (k : K.Cache M x) (p : y ≡ f x) (m : I.Live (port B O) y)
    (h : Prefix k p m) → snd (K.run M k (edits k p m h)) ≡ saved k p m h
  saved-run k p m Outer.here = refl
  saved-run {x} k p m (Outer.event u h) =
    congS (λ l → snd (K.run M l tail)) (substRefl {B = K.Cache M} next)
    ∙ saved-run next (snd edge) (I.react m (fst edge)) h
    where
    next = updated {x} k u
    edge = delivery {x} k p u
    tail = edits next (snd edge) (I.react m (fst edge)) h

  -- At the cut, the actual captured wire is the wire built from the
  -- saved cache and the alignment from the received inner prefix.
  recovery : ∀ {x y} (k : K.Cache M x) (p : y ≡ f x) (m : I.Live (port B O) y)
    (h : Prefix k p m) →
    let capture = Entry.capture (resident k p) m h
    in Σ[ q ∈ (Inner.cut (Entry.Capture.received capture) ≡ f (Outer.cut h)) ]
       (Entry.Capture.routing capture ≡ resident (saved k p m h) q)
  recovery k p m Outer.here = p , refl
  recovery {x} k p m (Outer.event u h) = recovery (updated {x} k u) (snd edge) (I.react m (fst edge)) h
    where edge = delivery {x} k p u

  correct-at-cut : ∀ (read : D.State B → O) {x y} (k : K.Cache M x) (p : y ≡ f x)
    (h : Prefix k p (observe B read y)) →
    Outer.resume h ≡ observe A (λ t → read (f t)) (Outer.cut h)
  correct-at-cut read k p Outer.here = correct read k p
  correct-at-cut read {x} k p (Outer.event u h) =
    correct-at-cut read (updated {x} k u) (snd (delivery {x} k p u)) h

module StackCut where
  open import Cubical.Data.Nat.Base using (ℕ)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open K.StackMaximum using (stackEdits; displayedEdits; maximum; peakMachine; pop; initialize; erase)
  private
    module R = Through {A = stackEdits} {B = displayedEdits} {f = maximum} peakMachine {O = ℕ}
    module Entry = I.Through {S = port displayedEdits ℕ} {T = port stackEdits ℕ}
    xs = 9 ∷ 7 ∷ 4 ∷ 1 ∷ []
    k = initialize xs
    display = observe displayedEdits (λ n → n) (maximum xs)
    live = I.attach (R.resident {x = xs} k refl) display

  twice : R.Outer.Prefix live
  twice = R.Outer.event pop (R.Outer.event pop R.Outer.here)

  deliveries : Entry.Capture.received (Entry.capture (R.resident {x = xs} k refl) display twice)
               ≡ R.Inner.event 7 (R.Inner.event 4 R.Inner.here)
  deliveries = refl

  saved-peaks : erase (R.Outer.cut twice) (R.saved {x = xs} k refl display twice) ≡ 4 ∷ 1 ∷ []
  saved-peaks = refl

  -- Open the display at the saved cut and submit one more actual event.
  resumed : I.offer (R.Outer.resume twice) ≡ 4
  resumed = refl

  next : I.offer (I.react (R.Outer.resume twice) pop) ≡ 1
  next = refl
