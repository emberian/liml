{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCompactHistory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (yes; no)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeWireImage as I
import GenerativeKeyCheckpoint as Key
import GenerativeKeyContraction as K
import GenerativeKeyTrace as T

Words = List ℕ

record Proposal : Type where
  constructor at
  field occurrence : Words
        claim : Maybe Words

data Paid : Maybe Words → Words → Type where
  free : ∀ {ws} → Paid nothing ws
  exact : ∀ {c ws} → ws ≡ c → Paid (just c) ws

data Fits : List Proposal → List T.Stop → Type where
  nil : Fits [] []
  cons : ∀ {p c w ps ss} → Paid c w → Fits ps ss → Fits (at p c ∷ ps) (T.stop p w ∷ ss)

compact : List T.Stop → List Proposal
compact = map (λ s → at (T.Stop.occurrence s) nothing)

retains-sites : (ss : List T.Stop) → Fits (compact ss) ss
retains-sites [] = nil
retains-sites (T.stop p w ∷ ss) = cons free (retains-sites ss)

record Expansion {Γ a} (u : N.ExprCode Γ a) (ps : List Proposal) : Type where
  constructor expanded
  field
    stops : List T.Stop
    terminal : N.ExprCode Γ a
    trail : T.Steps stops u terminal
    honors : Fits ps stops

private
  bind : ∀ {A B : Type} → Maybe A → (A → Maybe B) → Maybe B
  bind nothing _ = nothing
  bind (just x) f = f x

  check : (c : Maybe Words) → (ws : Words) → Maybe (Paid c ws)
  check nothing _ = just free
  check (just c) ws with discreteList discreteℕ ws c
  ... | yes p = just (exact p)
  ... | no _ = nothing

  accepts : ∀ {c ws} → Paid c ws → Σ[ h ∈ Paid c ws ] check c ws ≡ just h
  accepts free = free , refl
  accepts {just c} {ws} (exact eq) with discreteList discreteℕ ws c
  ... | yes p = exact p , refl
  ... | no ne = rec (ne eq)

  push : ∀ {Γ a p c ps} {u v : N.ExprCode Γ a} → K.Step p u v → Paid c (T.code v) →
    Expansion v ps → Expansion u (at p c ∷ ps)
  push {p = p} {v = v} e h (expanded ss z t paid) =
    expanded (T.stop p (T.code v) ∷ ss) z (T.more e refl t) (cons h paid)

-- Each occurrence is reduced at exactly the term reached by its prefix.
-- An optional imported residual must match before the next step is taken.
expand : ∀ {Γ a} (u : N.ExprCode Γ a) (ps : List Proposal) → Maybe (Expansion u ps)
expand u [] = just (expanded [] u T.done nil)
expand u (at p c ∷ ps) = bind (K.step p u) λ { (v , e) →
  bind (check c (T.code v)) λ h → map-Maybe (push e h) (expand v ps) }

complete : ∀ {Γ a ss ps} {u z : N.ExprCode Γ a} → T.Steps ss u z → Fits ps ss →
  Σ[ b ∈ Expansion u ps ] (expand u ps ≡ just b) × (Expansion.stops b ≡ ss)
complete T.done nil = expanded [] _ T.done nil , refl , refl
complete (T.more {p = p} {ss = ss} {v = v} e eq t) (cons {c = c} {ps = ps} paid fits)
  with complete t fits | accepts (subst (Paid c) (sym eq) paid)
... | rest , checked , back | h , yes-h =
  push e h rest ,
  (cong (λ m → bind m λ { (w , f) → bind (check c (T.code w)) λ k → map-Maybe (push f k) (expand w ps) })
      (K.computes e)
    ∙ cong (λ m → bind m λ k → map-Maybe (push e k) (expand v ps)) yes-h
    ∙ cong (map-Maybe (push e h)) checked) ,
  cong₂ _∷_ (cong (T.stop p) eq) back

recover-stops : ∀ {Γ a ss} {u z : N.ExprCode Γ a} → T.Steps ss u z →
  map-Maybe Expansion.stops (expand u (compact ss)) ≡ just ss
recover-stops {ss = ss} trail with complete trail (retains-sites ss)
... | out , accepted , same = cong (map-Maybe Expansion.stops) accepted ∙ cong just same

pack : List T.Stop → Words
pack [] = []
pack (T.stop _ ws ∷ ss) = length ws ∷ (ws ++ pack ss)

expand-words : (im : I.Image) → List Proposal → Words
expand-words im ps with I.open-image im
... | no _ = []
... | yes o with expand (Key.original-key o) ps
...   | nothing = []
...   | just out = 1 ∷ pack (Expansion.stops out)
