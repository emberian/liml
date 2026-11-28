{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGateReflection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import GenerativeRequestGate as G

-- An index counts each admitted obligation up to the first refusal.
-- Thus two independent implementations can compare the first missing
-- obligation while retaining different witnesses for earlier stages.
data Trace : List Type → ℕ → Type₁ where
  done : Trace [] zero
  stop : ∀ {X xs} → (X → ⊥) → Trace (X ∷ xs) zero
  next : ∀ {X xs n} → X → Trace xs n → Trace (X ∷ xs) (suc n)

determinate : ∀ {xs a b} → Trace xs a → Trace xs b → a ≡ b
determinate done done = refl
determinate (stop _) (stop _) = refl
determinate (stop h) (next p _) = rec (h p)
determinate (next p _) (stop h) = rec (h p)
determinate (next _ f) (next _ g) = cong suc (determinate f g)

data Backs : List Type → List Type → Type₁ where
  nil : Backs [] []
  both : ∀ {X Y xs ys} → (X → Y) → (Y → X) → Backs xs ys → Backs (X ∷ xs) (Y ∷ ys)

relate : ∀ {xs ys n} → Backs xs ys → Trace xs n → Trace ys n
relate nil done = done
relate (both _ b _) (stop h) = stop (λ p → h (b p))
relate (both a _ rest) (next p r) = next (a p) (relate rest r)

rank : G.Status → ℕ
rank G.key-error = 0
rank G.permit-error = 1
rank G.destination-error = 2
rank G.callback-error = 3
rank G.ready = 4

stage : ℕ → G.Status
stage zero = G.key-error
stage (suc zero) = G.permit-error
stage (suc (suc zero)) = G.destination-error
stage (suc (suc (suc zero))) = G.callback-error
stage (suc (suc (suc (suc _)))) = G.ready

rank-restores : (s : G.Status) → stage (rank s) ≡ s
rank-restores G.key-error = refl
rank-restores G.permit-error = refl
rank-restores G.destination-error = refl
rank-restores G.callback-error = refl
rank-restores G.ready = refl

module For (K W D C R : Type) (assemble : K → W → D → C → R) where
  module Gate = G.Gate K W D C R assemble
  Conditions = K ∷ W ∷ D ∷ C ∷ []
  read : (d : Gate.Decision) → Trace Conditions (rank (Gate.grade d))
  read (Gate.accept (Gate.checked k w d c)) = next k (next w (next d (next c done)))
  read (Gate.refuse (Gate.bad-key h)) = stop h
  read (Gate.refuse (Gate.bad-permit k h)) = next k (stop h)
  read (Gate.refuse (Gate.bad-destination k w h)) = next k (next w (stop h))
  read (Gate.refuse (Gate.bad-callback k w d h)) = next k (next w (next d (stop h)))

same : ∀ {xs ys} {s t : G.Status} → Backs xs ys → Trace xs (rank s) → Trace ys (rank t) → s ≡ t
same {s = s} {t} f p q = sym (rank-restores s) ∙ cong stage (determinate (relate f p) q) ∙ rank-restores t
