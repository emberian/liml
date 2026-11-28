{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxClock where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; _+_; 0≢1-ℤ)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.S1.Base as C
import ReflectedParametricGrowth
import ResidentProtocol as RP
import ConversionSyntax
open import ConversionSyntaxClockFrame

open ReflectedParametricGrowth.Clock.E using (Grown)

data Width : Type₀ where narrow wide : Width

Visible : Width → C.S¹ → Type₀
Visible narrow x = C.helix x
Visible wide x = Grown x

reply : ∀ m {x} → Visible m x → Grown x
reply narrow = inl
reply wide r = r

data Cut : Type₀ where
  ready : Width → (x : C.S¹) → C.helix x → Cut
  waiting : (x : C.S¹) → C.helix x → Grown x → Cut
  returned : (x : C.S¹) (w : C.helix x) (r : Grown x) → Allowed x w r → Cut

data Command : Cut → Type₀ where
  tick : ∀ {m x w} → x ≡ x → Command (ready m x w)
  grow : ∀ {x w} → Command (ready narrow x w)
  ask : ∀ {m x w} → Command (ready m x w)
  resume : ∀ {x w r} → Command (waiting x w r)

Answer : ∀ {s} → Command s → Type₀
Answer (tick _) = Unit
Answer grow = Unit
Answer (ask {m} {x}) = Visible m x
Answer (resume {x} {w} {r}) = Allowed x w r

next : ∀ {s} (c : Command s) → Answer c → Cut
next (tick {m} {x} {w} p) _ = ready m x (subst C.helix p w)
next (grow {x} {w}) _ = ready wide x w
next (ask {m} {x} {w}) v = waiting x w (reply m v)
next (resume {x} {w} {r}) h = returned x w r h

signature : RP.Signature ℓ-zero ℓ-zero ℓ-zero
RP.Signature.World signature = Cut
RP.Signature.Command signature = Command
RP.Signature.Answer signature _ = Answer
RP.Signature.next signature _ = next

module L = ConversionSyntax.Language signature using (Script; normal; pure; request; seq; _≈_; sound)
module P = RP.Protocol signature using (Program; ret; call; Play; end; value)

-- A sequential source term resumes from its real intermediate cut.
data At (m : Width) (x : C.S¹) : Cut → Type₀ where
  here : (w : C.helix x) → At m x (ready m x w)

Output : Cut → Type₀
Output (ready _ _ _) = ⊥
Output (waiting _ _ _) = ⊥
Output (returned x w r h) = Frame x

advance : ∀ {m x} (w : C.helix x) (p : x ≡ x) → L.Script (At m x) (ready m x w)
advance w p = L.request (tick p) (λ _ → L.pure (here (subst C.helix p w)))

expand : ∀ {x} (w : C.helix x) → L.Script (At wide x) (ready narrow x w)
expand w = L.request grow (λ _ → L.pure (here w))

submit : ∀ {m x} (w : C.helix x) → L.Script Output (ready m x w)
submit {m} {x} w = L.request ask λ v → L.request resume λ h →
  L.pure (w , reply m v , h)

-- Rotate the narrow cut, install the fresh channel, rotate the grown cut,
-- then request a response and ask for its dependent resumption witness.
staged : ∀ {x} (p q : x ≡ x) (w : C.helix x) → L.Script Output (ready narrow x w)
staged p q w = L.seq (advance w p) λ { _ (here mid) →
  L.seq (expand mid) λ { _ (here installed) →
    L.seq (advance installed q) λ { _ (here issued) → submit issued } } }

issued : ∀ {x} → x ≡ x → x ≡ x → C.helix x → C.helix x
issued p q w = subst C.helix q (subst C.helix p w)

module Run {x} (p q : x ≡ x) (w : C.helix x) where
  execution = L.normal (staged p q w)
  final-warrant = issued p q w

  Witnesses = Σ[ r ∈ Grown x ] Allowed x final-warrant r

  play : Witnesses → P.Play execution
  play (r , h) = tt , tt , tt , r , h , tt*

  extract : P.Play execution → Witnesses
  extract (tt , tt , tt , r , h , tt*) = r , h

  exact : P.Play execution ≃ Witnesses
  exact = isoToEquiv (iso extract play (λ _ → refl)
    (λ { (tt , tt , tt , r , h , tt*) → refl }))

  result : (a : Witnesses) → P.value execution (play a) ≡ (final-warrant , a)
  result (r , h) = refl

  old-play fresh-play : P.Play execution
  old-play = play (inl final-warrant , refl)
  fresh-play = play (inr (mirror x final-warrant) , refl)

  end-fresh : P.end execution fresh-play ≡ returned x final-warrant (inr (mirror x final-warrant)) refl
  end-fresh = refl

-- Winding then unwinding leaves the same final warrant as an idle journey.
-- Their first primitive calls are nevertheless distinguishable by the helix.
roundtrip : ∀ {x} (p : x ≡ x) (w : C.helix x) → issued p (sym p) w ≡ w
roundtrip p w = subst⁻Subst C.helix p w

clock : Cut → C.S¹
clock (ready _ x _) = x
clock (waiting x _ _) = x
clock (returned x _ _ _) = x

first-path : ∀ {s} {A : Cut → Type₀} → P.Program A s → clock s ≡ clock s
first-path (P.ret _) = refl
first-path (P.call (tick p) _) = p
first-path (P.call grow _) = refl
first-path (P.call ask _) = refl
first-path (P.call resume _) = refl

first-winding : ∀ {A : Cut → Type₀} {w} → P.Program A (ready narrow C.base w) → ℤ
first-winding c = C.winding (first-path c)

distinct-detour : (w : ℤ) → L.normal (staged refl refl w) ≡
  L.normal (staged (route oneℤ) (sym (route oneℤ)) w) → ⊥
distinct-detour w h = 0≢1-ℤ (cong first-winding h ∙ W.count-replay oneℤ)

not-convertible : (w : ℤ) → staged refl refl w L.≈ staged (route oneℤ) (sym (route oneℤ)) w → ⊥
not-convertible w d = distinct-detour w (L.sound d)

-- Even the full terminal answer with its dependent witness admits replay
-- across these detours. Their normalized programs differ at the first cut.
same-completions : (p q : C.ΩS¹) (w : ℤ) →
  P.Play (L.normal (staged p (sym p) w)) ≃ P.Play (L.normal (staged q (sym q) w))
same-completions p q w = Run.exact p (sym p) w
  ∙ₑ pathToEquiv (cong (λ a → Σ[ r ∈ Grown C.base ] Allowed C.base a r)
                         (roundtrip p w ∙ sym (roundtrip q w)))
  ∙ₑ invEquiv (Run.exact q (sym q) w)

-- If the second clock is idle, the evidence for a cached fresh zero fails
-- after a single positive turn even though the frame now accepts fresh cases.
module OneTurn where
  module R = Run (route oneℤ) refl zeroℤ

  shifted : R.final-warrant ≡ oneℤ
  shifted = substRefl {B = C.helix} {x = C.base} (subst C.helix (route oneℤ) zeroℤ)
            ∙ W.carry-replay oneℤ zeroℤ

  no-stale-receipt : (ρ : P.Play R.execution) → fst (R.extract ρ) ≡ inr zeroℤ → ⊥
  no-stale-receipt ρ stale = stale-fresh
    (transport (λ i → Allowed C.base (shifted i) (stale i)) (snd (R.extract ρ)))
