{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartItinerary where

open import Cubical.Foundations.Prelude hiding (_▷_)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivFun)
open import Cubical.Foundations.HLevels using (isSetΣ)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.List.Base using (_++_)
open import Cubical.Data.List.Properties using (isOfHLevelList)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-cong-equiv-snd; ≃-×)
open import ReplyUniverse using (Words; registers)
open import ReplyUniverseTyping using (Formed)
import ReplyUniverseCut as Cut
import ReplyExperimentChartSyntax as C
import ReplyExperimentChartPlays as E

-- The first chart is evaluated at the recipient's parameters. The last
-- chart produces the parameters expected by the saved experiment.
data Itinerary : ℕ → ℕ → Type where
  home : ∀ {n} → Itinerary n n
  hop : ∀ {a b c} → C.Chart a b → Itinerary b c → Itinerary a c

arrive : ∀ {a b} → Itinerary a b → C.Values a → C.Values b
arrive home x = x
arrive (hop s r) x = arrive r (C.act s x)

_▷_ : ∀ {a b c} → Itinerary a b → Itinerary b c → Itinerary a c
home ▷ t = t
hop s r ▷ t = hop s (r ▷ t)

arrive-twice : ∀ {a b c} (r : Itinerary a b) (s : Itinerary b c) (x : C.Values a) →
  arrive (r ▷ s) x ≡ arrive s (arrive r x)
arrive-twice home s x = refl
arrive-twice (hop t r) s x = arrive-twice r s (C.act t x)

flatten : ∀ {a b} → Itinerary a b → C.Chart a b
flatten {a} home = C.identity a
flatten (hop t r) = C.compose t (flatten r)

same-values : ∀ {a b} (r : Itinerary a b) (x : C.Values a) → C.act (flatten r) x ≡ arrive r x
same-values home x = C.act-id x
same-values (hop t r) x = C.act-compose t (flatten r) x ∙ same-values r (C.act t x)

module At {e} (Facts : ℕ → ℕ → ℕ → Type e) {Γ p} (d : Formed Γ p) (vs : Words)
          (env : Cut.At.C.Env Facts Γ (registers vs)) (past : Words) where
  module P = E.At Facts d vs env past
  module A = C.AtCut Facts

  -- A resident application retains the demanded evidence of *each*
  -- visited chart. Authorization can distinguish equal output programs.
  Supports : ∀ {a b} → Itinerary a b → Type e
  Supports home = Unit*
  Supports (hop s r) = A.Debt s × Supports r

  authorize-flat : ∀ {a b} (r : Itinerary a b) → Supports r → A.Debt (flatten r)
  authorize-flat {a} home _ = A.identity-ok a
  authorize-flat (hop t r) (dt , ds) = A.composite-ok t (flatten r) (dt , authorize-flat r ds)

  split-support : ∀ {a b c} (r : Itinerary a b) (s : Itinerary b c) →
    Supports (r ▷ s) ≃ (Supports r × Supports s)
  split-support home s = isoToEquiv (iso (λ h → tt* , h) snd (λ _ → refl) (λ _ → refl))
  split-support (hop t r) s =
    let e = split-support r s in
    _∙ₑ_ (Σ-cong-equiv-snd λ _ → e)
      (isoToEquiv (iso (λ { (d , u , v) → (d , u) , v }) (λ { ((d , u) , v) → d , u , v })
                       (λ _ → refl) (λ _ → refl)))

  Instance : ∀ {a b} → Itinerary a b → C.Values a → Type e
  Instance r x = Supports r × P.Future (E.words (arrive r x))

  -- Associating stages has an inverse on the *proof-carrying* instance.
  -- There is no claim that the fused tuple has an inverse on its debts.
  split-instance : ∀ {a b c} (r : Itinerary a b) (s : Itinerary b c) (x : C.Values a) →
    Instance (r ▷ s) x ≃ (Supports r × Instance s (arrive r x))
  split-instance r s x =
    ≃-× (split-support r s) (pathToEquiv (cong (λ v → P.Future (E.words v)) (arrive-twice r s x)))
    ∙ₑ isoToEquiv (iso (λ { ((a , b) , u) → a , b , u }) (λ { (a , b , u) → (a , b) , u })
                        (λ _ → refl) (λ _ → refl))

  split-receipt : ∀ {a b c} (r : Itinerary a b) (s : Itinerary b c) (x : C.Values a) (h : Instance (r ▷ s) x) →
    P.receipt (snd (snd (equivFun (split-instance r s x) h))) ≡ P.receipt (snd h)
  split-receipt r s x (debt , u) =
    cong (P.receipt {xs = E.words (arrive s (arrive r x))})
      (fromPathP (P.lift-move (cong E.words (arrive-twice r s x)) u))

  -- Fix one complete execution, including any higher warrant it carries.
  -- Its admissible parameterizations form a set because the *numeric*
  -- endpoints form a set. This gives path-independent reassociation over
  -- this receipt while permitting P to distinguish arbitrary receipt paths.
  module Receipt (rest : Words) (α : P.Play) where
    Matches : Words → Type
    Matches xs = P.fields α ≡ (past ++ xs) ++ rest

    Mark = Σ Words Matches
    private
      words-set = isOfHLevelList 0 isSetℕ
      match-prop : ∀ xs → isProp (Matches xs)
      match-prop xs = words-set _ _
      marks-set : isSet Mark
      marks-set = isSetΣ words-set (λ xs → isProp→isSet (match-prop xs))

    view : (z : Mark) → P.Future (fst z)
    view z = rest , α , snd z

    route : (x y : Mark) → fst x ≡ fst y → x ≡ y
    route x y = Σ≡Prop match-prop

    module Observation {w} (V : (xs : Words) → P.Future xs → Type w) where
      Vary : Mark → Type w
      Vary z = V (fst z) (view z)

      along : (x y : Mark) → fst x ≡ fst y → Vary x → Vary y
      along x y q = subst Vary (route x y q)

      identity : (x : Mark) (v : Vary x) → along x x refl v ≡ v
      identity x v = cong (λ (k : x ≡ x) → subst Vary k v) (marks-set x x (route x x refl) refl) ∙ substRefl {B = Vary} v

      compose : (x y z : Mark) (q : fst x ≡ fst y) (r : fst y ≡ fst z) (v : Vary x) →
        along x z (q ∙ r) v ≡ along y z r (along x y q v)
      compose x y z q r v =
        cong (λ (k : x ≡ z) → subst Vary k v) (marks-set x z (route x z (q ∙ r)) (route x y q ∙ route y z r))
        ∙ substComposite Vary (route x y q) (route y z r) v

      -- Arbitrary parallel itineraries between these admitted encodings
      -- agree on their action at this receipt; V itself need not be a set.
      parallel : (x y : Mark) (q r : fst x ≡ fst y) (v : Vary x) → along x y q v ≡ along x y r v
      parallel x y q r v = cong (λ (k : x ≡ y) → subst Vary k v) (marks-set x y (route x y q) (route x y r))
