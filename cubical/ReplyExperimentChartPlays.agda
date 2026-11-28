{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartPlays where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; invEq; equivFun)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Properties using (isSetℕ)
open import Cubical.Data.List.Base as List using ([]; _∷_; _++_)
open import Cubical.Data.List.Properties using (isOfHLevelList)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv; Σ-contractSnd)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁)
open import ReplyUniverse using (Words; registers)
open import ReplyUniverseTyping using (Formed)
import ReplyUniverseCut as Cut
import ReplyExperimentChartSyntax as C
import ReplyExperimentChartDescent as D

words : ∀ {n} → C.Values n → Words
words C.[] = []
words (x C.∷ xs) = x ∷ words xs

module At {e} (Facts : ℕ → ℕ → ℕ → Type e) {Γ p} (d : Formed Γ p) (vs : Words)
          (env : Cut.At.C.Env Facts Γ (registers vs)) (past : Words) where
  module F = Cut.At Facts
  module M = F.M
  machine = M.run d vs env
  Play = M.P.Play machine
  fields = M.fields machine

  -- A screenshot fixes its consumed past. Experiment parameters prescribe
  -- the next fields; the remaining suffix and all the play’s proofs survive.
  Future : Words → Type e
  Future xs = Σ[ rest ∈ Words ] fiber fields ((past ++ xs) ++ rest)

  executable : (xs : Words) →
    Future xs ≃ (Σ[ rest ∈ Words ] F.Complete p vs ((past ++ xs) ++ rest))
  executable xs = Σ-cong-equiv-snd λ rest →
    let all = (past ++ xs) ++ rest in
    Σ-cong-equiv-fst {B = λ z → fst z ≡ all} (M.complete machine)
    ∙ₑ invEquiv (fiberProjEquiv Words (M.Reasons machine) all)
    ∙ₑ F.at-prefix d vs env all

  receipt : ∀ {xs} → Future xs → Play
  receipt u = fst (snd u)

  move : ∀ {xs ys} → xs ≡ ys → Future xs → Future ys
  move q (rest , α , h) = rest , α , h ∙ cong (λ xs → (past ++ xs) ++ rest) q

  lift-move : ∀ {xs ys} (q : xs ≡ ys) (u : Future xs) → PathP (λ i → Future (q i)) u (move q u)
  lift-move q (rest , α , h) i = rest , α , compPath-filler h (cong (λ xs → (past ++ xs) ++ rest) q) i

  move-compose : ∀ {x y z} (q : x ≡ y) (s : y ≡ z) (u : Future x) →
    move (q ∙ s) u ≡ move s (move q u)
  move-compose q s u = sym (fromPathP (lift-move (q ∙ s) u)) ∙ substComposite Future q s u
    ∙ cong (subst Future s) (fromPathP (lift-move q u)) ∙ fromPathP (lift-move s (move q u))

  same-itinerary : ∀ {x y} (q s : x ≡ y) (u : Future x) → move q u ≡ move s u
  same-itinerary {x} {y} q s u = cong (λ t → move t u) (isOfHLevelList 0 isSetℕ x y q s)

  -- The predicate may inspect the full play, e.g. a future warrant,
  -- as well as the suffix and the two concatenation endpoints.
  module Forecast {w} (P : (xs : Words) → Future xs → Type w) where
    ForecastAt : ∀ {n} → C.Values n → Type _
    ForecastAt x = (u : Future (words x)) → P (words x) u

    pull : ∀ {n m} (chart : C.Chart n m) → ((y : C.Values m) → ForecastAt y) →
      (x : C.Values n) → ForecastAt (C.act chart x)
    pull chart f x = f (C.act chart x)

    evidence : ∀ {x y} (q : x ≡ y) (u : Future x) → P x u → P y (move q u)
    evidence q u = transport (λ i → P (q i) (lift-move q u i))

    -- If two charts are composed by substitution, move the *same* future
    -- execution across the coordinate equation before comparing forecasts.
    -- This judgment concerns admitted coordinates. Strict chart support
    -- may additionally retain checks from a discarded intermediate slot.
    composition : ∀ {a b c} (s : C.Chart a b) (t : C.Chart b c)
      (f : (y : C.Values c) → ForecastAt y) (x : C.Values a)
      (u : Future (words (C.act (C.compose s t) x))) →
      let eq = cong words (C.act-compose s t x) in
      evidence eq u (pull (C.compose s t) f x u) ≡ f (C.act t (C.act s x)) (move eq u)
    composition s t f x u = fromPathP
      (λ i → f (C.act-compose s t x i) (lift-move (cong words (C.act-compose s t x)) u i))

  -- Chart sites can include eligibility evidence at the receiving cut.
  module Parameters {a n} {Site : Type a} (coordinates : Site → C.Values n) where
    Target = Σ[ x ∈ C.Values n ] Future (words x)
    Sample = Σ[ s ∈ Site ] Future (words (coordinates s))

    image : Sample → Target
    image (s , u) = coordinates s , u

    -- Fix the *entire* target run. Once its parameter origin is given,
    -- the space of compatible source runs and paths back to it contracts.
    -- The forward map simply projects origin equality to numeric rows.
    origins : (x : C.Values n) (u : Future (words x)) → fiber image (x , u) ≃ fiber coordinates x
    origins x u = isoToEquiv (iso split join (λ _ → refl) (λ _ → refl))
      ∙ₑ Σ-contractSnd (λ { (_ , q) → isContrSinglP (λ i → Future (words (q (~ i)))) u })
      where
        Space = Σ[ o ∈ fiber coordinates x ] singlP (λ i → Future (words (snd o (~ i)))) u
        split : fiber image (x , u) → Space
        split ((s , v) , p) = (s , cong fst p) , v , λ i → snd (p (~ i))
        join : Space → fiber image (x , u)
        join ((s , q) , v , h) = (s , v) , λ i → q i , h (~ i)

    ReachableCover = (x : C.Values n) → Future (words x) → ∥ fiber coordinates x ∥₁

    -- Unreachable input parameters impose no condition on reconstruction.
    whole-cover : ReachableCover → (t : Target) → ∥ fiber image t ∥₁
    whole-cover covers (x , u) = Tr.map (invEq (origins x u)) (covers x u)

    necessary : ((t : Target) → ∥ fiber image t ∥₁) → ReachableCover
    necessary covers x u = Tr.map (equivFun (origins x u)) (covers (x , u))

    module ReachableGlue (covers : ReachableCover) = D.Cover image (whole-cover covers)

  module Atlas {a n} {Site : Type a} (coordinates : Site → C.Values n)
    (covers : ∀ x → ∥ fiber coordinates x ∥₁) where
    module Base = Parameters coordinates
    open Base public hiding (whole-cover)
    whole-cover = Base.whole-cover (λ x _ → covers x)
    module Glue = D.Cover image whole-cover
