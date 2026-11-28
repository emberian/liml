{-# OPTIONS --cubical --safe --guardedness #-}
module ClockProofTransformer where

open import Cubical.Foundations.Prelude hiding (comp)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lCancel)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_; _+_; _·_)
open import Cubical.Data.Int.Properties using (+Comm; +Assoc; -Cancel; discreteℤ)
open import Cubical.Data.Nat.Base using (zero; suc)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)

-- A program edits an independently arriving closed comparison, at any
-- type and dimension. Substituting an entire program for its input
-- composes transformations. No equality test on its operand is exposed.
data Program : Type where
  incoming stay : Program
  reverse : Program → Program
  then : Program → Program → Program

run : ∀ {ℓ} {X : Type ℓ} {x : X} → Program → x ≡ x → x ≡ x
run incoming h = h
run stay h = refl
run (reverse f) h = sym (run f h)
run (then f g) h = run f h ∙ run g h

feed : Program → Program → Program
feed f incoming = f
feed f stay = stay
feed f (reverse g) = reverse (feed f g)
feed f (then g k) = then (feed f g) (feed f k)

feed-law : ∀ {ℓ} {X : Type ℓ} {x : X} (f g : Program) (h : x ≡ x) →
  run (feed f g) h ≡ run g (run f h)
feed-law f incoming h = refl
feed-law f stay h = refl
feed-law f (reverse g) h = cong sym (feed-law f g h)
feed-law f (then g k) h = cong₂ _∙_ (feed-law f g h) (feed-law f k h)

natural : ∀ {ℓ m} {X : Type ℓ} {Y : Type m} (observe : X → Y)
  (f : Program) {x : X} (h : x ≡ x) → cong observe (run f h) ≡ run f (cong observe h)
natural observe incoming h = refl
natural observe stay h = refl
natural observe (reverse f) h = cong sym (natural observe f h)
natural observe (then f g) h = cong-∙ observe (run f h) (run g h)
  ∙ cong₂ _∙_ (natural observe f h) (natural observe g h)

wrap : ∀ {ℓ} {X : Type ℓ} {x : X} → x ≡ x → S¹ → X
wrap {x = x} h base = x
wrap h (loop i) = h i

degree : Program → ℤ
degree f = C.winding (run f loop)

power : ℤ → Program
power (pos zero) = stay
power (pos (suc n)) = then (power (pos n)) incoming
power (negsuc zero) = reverse incoming
power (negsuc (suc n)) = then (power (negsuc n)) (reverse incoming)

turns : (n : ℤ) → run (power n) loop ≡ C.intLoop n
turns (pos zero) = refl
turns (pos (suc n)) = cong (_∙ loop) (turns (pos n))
turns (negsuc zero) = refl
turns (negsuc (suc n)) = cong (_∙ sym loop) (turns (negsuc n))

represent : ∀ {ℓ} {X : Type ℓ} {x : X} (f : Program) (h : x ≡ x) →
  run f h ≡ cong (wrap h) (C.intLoop (degree f))
represent f h = sym (natural (wrap h) f loop) ∙ cong (cong (wrap h)) (sym (C.decodeEncode base (run f loop)))

agree : (f g : Program) → degree f ≡ degree g →
  ∀ {ℓ} {X : Type ℓ} {x : X} (h : x ≡ x) → run f h ≡ run g h
agree f g e h = represent f h ∙ cong (λ z → cong (wrap h) (C.intLoop z)) e ∙ sym (represent g h)

-- Completeness extends to every operation supplied with this naturality
-- law on small types, including operations defined outside Program. The
-- theorem classifies actions pointwise, keeping their coherence witnesses.
module External (op : (X : Type) (x : X) → x ≡ x → x ≡ x)
  (law : (X Y : Type) (f : X → Y) (x : X) (p : x ≡ x) →
    cong f (op X x p) ≡ op Y (f x) (cong f p)) where
  compiled = power (C.winding (op S¹ base loop))
  implements : (X : Type) (x : X) (h : x ≡ x) → run compiled h ≡ op X x h
  implements X x h = sym (natural (wrap h) compiled loop)
    ∙ cong (cong (wrap h)) (turns (C.winding (op S¹ base loop)) ∙ C.decodeEncode base (op S¹ base loop))
    ∙ law S¹ X (wrap h) base loop

private
  inverse-winding : (h : base ≡ base) → C.winding (sym h) ≡ - C.winding h
  inverse-winding h =
    cong (q +_) (sym (-Cancel p)) ∙ +Assoc q p (- p)
    ∙ cong (_+ (- p)) (sym (C.winding-hom (sym h) h) ∙ cong C.winding (lCancel h))
    ∙ +Comm (pos zero) (- p)
    where
    q = C.winding (sym h)
    p = C.winding h

power-count : (n : ℤ) (h : base ≡ base) → C.winding (run (power n) h) ≡ n · C.winding h
power-count (pos zero) h = refl
power-count (pos (suc n)) h = C.winding-hom (run (power (pos n)) h) h
  ∙ cong (_+ C.winding h) (power-count (pos n) h) ∙ +Comm _ (C.winding h)
power-count (negsuc zero) h = inverse-winding h
power-count (negsuc (suc n)) h = C.winding-hom (run (power (negsuc n)) h) (sym h)
  ∙ cong₂ _+_ (power-count (negsuc n) h) (inverse-winding h) ∙ +Comm _ (- C.winding h)

canonical : (f : Program) → degree (power (degree f)) ≡ degree f
canonical f = cong C.winding (turns (degree f)) ∙ C.windingℤLoop (degree f)

scale : (f : Program) (h : base ≡ base) → C.winding (run f h) ≡ degree f · C.winding h
scale f h = cong C.winding (agree f (power (degree f)) (sym (canonical f)) h) ∙ power-count (degree f) h

composition : (f g : Program) → degree (feed f g) ≡ degree g · degree f
composition f g = cong C.winding (feed-law f g loop) ∙ scale g (run f loop)

-- Changing the chosen origin of a loop commutes with every edit.
rebase : ∀ {ℓ} {X : Type ℓ} {x y : X} (e : x ≡ y) (f : Program) (h : x ≡ x) →
  subst (λ a → a ≡ a) e (run f h) ≡ run f (subst (λ a → a ≡ a) e h)
rebase e f h = fromPathP {A = λ i → e i ≡ e i}
  (λ i → run f (subst-filler (λ a → a ≡ a) e h i))

small-agreement : Program → Program → Type₁
small-agreement f g = (X : Type) (x : X) (h : x ≡ x) → run f h ≡ run g h

decide : (f g : Program) → Dec (small-agreement f g)
decide f g = inspect (discreteℤ (degree f) (degree g))
  where
  inspect : Dec (degree f ≡ degree g) → Dec (small-agreement f g)
  inspect (yes h) = yes (λ X x → agree f g h)
  inspect (no neq) = no (λ h → neq (cong C.winding (h S¹ base loop)))

-- The exported compiler uses structural integer arithmetic. It never
-- needs to normalize an ambient model of the circle to compile a script.
score : Program → ℤ
score incoming = pos 1
score stay = pos 0
score (reverse f) = - score f
score (then f g) = score f + score g

computes : (f : Program) → degree f ≡ score f
computes incoming = refl
computes stay = refl
computes (reverse f) = inverse-winding (run f loop) ∙ cong -_ (computes f)
computes (then f g) = C.winding-hom (run f loop) (run g loop) ∙ cong₂ _+_ (computes f) (computes g)
