{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReplayClock where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Int using (ℤ; _+_; _-_)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.HITs.S1.Base as Circle
import ConversionSyntaxReflected as C
import ReflectedParametricGrowth as Growth
import ReflectedWinding

module K = C.Source Unit (λ _ _ → Unit)
module S = K.O.S
module Clock = Growth.Clock
module W = ReflectedWinding.Closed

-- The first instrument supplies the *warrant* for the later editor.
-- The lexical output is indexed by the cut the instrument reaches.
guard : ∀ {Γ} → S.Key Γ → S.Key Γ
guard x = S.gate x x

Warrant : ∀ {Γ} → S.Key Γ → S.Ty Γ
Warrant x = S.reply (guard x)

origin : S.Key S.empty
origin = S.atom tt
Γ = S.empty S.▻ S.reply (S.gate origin (guard origin))
here : S.Key Γ
here = S.at origin S.drop
incoming = guard here
Δ = Γ S.▻ S.reply incoming
route : S.Key Δ
route = S.at here S.drop
b : S.Ty (S.names Γ)
b = Warrant S.last
Θ = S.names Γ S.▻ b
cut : S.Key Θ
cut = S.at S.last S.drop
result = S.bool (S.names Γ)

abstract
  cast : ∀ {Γ} {a b : S.Ty Γ} → a ≡ b → S.Tm Γ a → S.Tm Γ b
  cast {Γ} = subst (S.Tm Γ)

  cast-path : ∀ {Γ} {a b : S.Ty Γ} (e : a ≡ b) (v : S.Tm Γ a) →
              PathP (λ i → S.Tm Γ (e i)) v (cast e v)
  cast-path {Γ} = subst-filler (S.Tm Γ)

private
  instrument-permit : S.Tm Γ (S.reply (S.gate here incoming))
  instrument-permit = cast (cong (λ z → S.reply (S.gate here z)) (S.gate-pull origin origin S.drop))
    (cast (cong S.reply (S.gate-pull origin (guard origin) S.drop))
      (cast (S.reply-pull (S.gate origin (guard origin)) S.drop) S.var))

  ticket-proj = S.reply-pull (guard here) (S.drop {a = S.reply incoming})
  ticket-gate = cong S.reply (S.gate-pull here here (S.drop {a = S.reply incoming}))
  instrument-ticket : S.Tm Δ (Warrant route)
  instrument-ticket = cast ticket-gate (cast ticket-proj S.var)

  handoff-proj = S.reply-pull (guard S.last) (S.drop {a = b})
  handoff-gate = cong S.reply (S.gate-pull S.last S.last (S.drop {a = b}))
  editor-permit : S.Tm Θ (Warrant cut)
  editor-permit = cast handoff-gate (cast handoff-proj S.var)

  -- Repackage a local warrant in the result telescope. Each of these
  -- structural conversions denotes a constant family in any ground.
  p₁ = sym (cong Warrant (S.last-plug route))
  p₂ = sym (cong S.reply (S.gate-pull S.last S.last (S.plug route)))
  p₃ = sym (S.reply-pull (guard S.last) (S.plug route))
  liftΔ = S.lift-name (S.drop {a = S.reply incoming})
  p₄ = sym (cong (λ k → S.pull (Warrant k) (S.plug route)) (S.last-lift (S.drop {a = S.reply incoming})))
  p₅ = sym (cong (λ k → S.pull (S.reply k) (S.plug route)) (S.gate-pull S.last S.last liftΔ))
  p₆ = sym (cong (λ a → S.pull a (S.plug route)) (S.reply-pull (guard S.last) liftΔ))

  pack : S.Tm Δ (Warrant route) → S.Tm Δ (S.pull (S.pull b liftΔ) (S.plug route))
  pack v = cast p₆ (cast p₅ (cast p₄ (cast p₃ (cast p₂ (cast p₁ v)))))

turn : ℤ → route ≡ route
turn n = cong (λ k → S.at (S.at k S.drop) S.drop) (W.replay n)

carried : ℤ → S.Tm Δ (Warrant route)
carried n = cast (cong Warrant (turn n)) instrument-ticket

capture : ℤ → K.Code Γ here b
capture n = K.ask C.instrument incoming instrument-permit route
  (K.cross route (turn n) (K.returnᶜ (pack (carried n))))

-- The editor warrant is the lexical value at the reached cut. Its reply
-- is retained in the actual receipt even though the final value is false.
finish : K.Code Θ cut (S.pull result (S.lift-name (K.back b)))
finish = K.ask C.editor cut editor-permit (S.at cut S.drop)
  (K.returnᶜ (S.inst (S.inst (S.inst (S.bit false) (S.lift-name (K.back b)))
      (S.lift-name S.drop)) (S.plug (S.at cut S.drop))))

resident : ℤ → K.Code Γ here result
resident n = K.letᶜ b (capture n) finish
