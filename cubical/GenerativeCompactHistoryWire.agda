{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCompactHistoryWire where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (++-assoc; ++-unit-r)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeKeyTrace as T
import GenerativeCompactHistory as C

private
  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing _ = nothing
  bind (just x) f = f x

  slice : ℕ → C.Words → Maybe (C.Words × C.Words)
  slice 0 ws = just ([] , ws)
  slice (suc n) [] = nothing
  slice (suc n) (x ∷ xs) = map-Maybe (λ { (taken , rest) → x ∷ taken , rest }) (slice n xs)

  slice-computes : (ws tail : C.Words) → slice (length ws) (ws ++ tail) ≡ just (ws , tail)
  slice-computes [] tail = refl
  slice-computes (x ∷ xs) tail =
    cong (map-Maybe (λ { (taken , rest) → x ∷ taken , rest })) (slice-computes xs tail)

  nonempty : ∀ {Γ a} (u : N.ExprCode Γ a) → Σ[ n ∈ ℕ ] length (T.code u) ≡ suc n
  nonempty (N.varC _) = _ , refl
  nonempty (N.lamC _ _) = _ , refl
  nonempty (N.appC _ _) = _ , refl
  nonempty (N.pairC _ _ _) = _ , refl
  nonempty (N.firstC _) = _ , refl
  nonempty (N.secondC _) = _ , refl
  nonempty (N.asC _ _) = _ , refl

  chunk : ℕ → C.Words → Maybe (C.Words × C.Words)
  chunk 0 _ = nothing
  chunk (suc n) wire = slice (suc n) wire

  chunk-computes : (ws tail : C.Words) {n : ℕ} → length ws ≡ suc n →
    chunk (length ws) (ws ++ tail) ≡ just (ws , tail)
  chunk-computes ws tail {n} nonzero = cong (λ w → chunk w (ws ++ tail)) nonzero
    ∙ cong (λ w → slice w (ws ++ tail)) (sym nonzero) ∙ slice-computes ws tail

  add : C.Words → C.Words → List T.Stop × C.Words → List T.Stop × C.Words
  add p ws (ss , extra) = T.stop p ws ∷ ss , extra

  read : List C.Proposal → C.Words → Maybe (List T.Stop × C.Words)
  read [] wire = just ([] , wire)
  read (_ ∷ _) [] = nothing
  read (C.at p c ∷ ps) (n ∷ ws) = bind (chunk n ws) λ { (taken , rest) →
    map-Maybe (add p taken) (read ps rest) }

  round : ∀ {Γ a ps ss} {u v : N.ExprCode Γ a} → T.Steps ss u v → C.Fits ps ss →
    (extra : C.Words) → read ps (C.pack ss ++ extra) ≡ just (ss , extra)
  round T.done C.nil extra = refl
  round (T.more {p = p} {w} {ss} {v = v} _ eq t) (C.cons {ps = ps} _ fits) extra =
    cong (λ ws → bind (chunk (length w) ws) λ { (taken , rest) →
      map-Maybe (add p taken) (read ps rest) })
      (++-assoc w (C.pack ss) extra)
    ∙ cong (λ m → bind m λ { (taken , rest) →
      map-Maybe (add p taken) (read ps rest) })
      (chunk-computes w (C.pack ss ++ extra) (sym (cong length eq) ∙ snd (nonempty v)))
    ∙ cong (map-Maybe (add p w)) (round t fits extra)

  exact-end : List T.Stop × C.Words → Maybe (List T.Stop)
  exact-end (ss , []) = just ss
  exact-end (_ , _ ∷ _) = nothing

-- This is the host projection: require success tag 1, every positive
-- declared length, exactly as many rows as addresses, and no excess words.
unpack : List C.Proposal → C.Words → Maybe (List T.Stop)
unpack ps (1 ∷ wire) = bind (read ps wire) exact-end
unpack _ _ = nothing

round-trip : ∀ {Γ a ps} {u : N.ExprCode Γ a} (out : C.Expansion u ps) →
  unpack ps (1 ∷ C.pack (C.Expansion.stops out)) ≡ just (C.Expansion.stops out)
round-trip {ps = ps} (C.expanded ss v t fits) = cong (λ m → bind m exact-end)
  (cong (read ps) (sym (++-unit-r (C.pack ss))) ∙ round t fits [])
