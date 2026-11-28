{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyExperimentChartGrowth where

open import Cubical.Foundations.Prelude renaming (J to path-induction)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_; equivFun; invEq; secEq; fiber; invEquiv; equivΠ; equivΠCod)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; map-Maybe; just; nothing)
open import Cubical.Data.Sigma using (_×_; ≃-×; Σ-cong-equiv-snd; Σ-cong-equiv-fst; Σ-Π-≃)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Unit.Base using (tt*)
import ReplyUniverse as R
import ReplyUniverseTyping as T
import ReplyUniverseCut as Cut
import ReplyUniverseGrowth as G
import ReplyExperimentChartSyntax as C
import ReplyExperimentChartItinerary as I
import ReplyExperimentChartPlays as Plays

-- These lists count occurrences. Two reads of one fact can carry distinct
-- witnesses, even on stages which are subsequently discarded.
tuple-occurrences : ∀ {a b} → C.Chart a b → List R.Fact
tuple-occurrences C.[] = []
tuple-occurrences (t C.∷ ts) = R.support (C.erase t) ++ tuple-occurrences ts

chart-occurrences : ∀ {a b} → I.Itinerary a b → List R.Fact
chart-occurrences I.home = []
chart-occurrences (I.hop t r) = tuple-occurrences t ++ chart-occurrences r

itinerary-manifest : ∀ {a b} → R.Program → R.Words → R.Words →
  I.Itinerary a b → C.Values a → R.Words → Maybe (List R.Fact)
itinerary-manifest p vs past r x rest = map-Maybe (chart-occurrences r ++_)
  (G.manifest p vs ((past ++ Plays.words (I.arrive r x)) ++ rest))

module At {e} (J : ℕ → ℕ → ℕ → Type e) {Γ p} (d : T.Formed Γ p) (vs : R.Words)
  (env : Cut.At.C.Env J Γ (R.registers vs)) (past : R.Words) where
  module It = I.At J d vs env past
  module M = G.At J

  tuple-exact : ∀ {a b} (s : C.Chart a b) → It.A.Debt s ≃ M.All (tuple-occurrences s)
  tuple-exact C.[] = idEquiv _
  tuple-exact (t C.∷ ts) = ≃-× (M.terms (C.erase t)) (tuple-exact ts)
    ∙ₑ M.append-all (R.support (C.erase t)) (tuple-occurrences ts)

  stages-exact : ∀ {a b} (r : I.Itinerary a b) → It.Supports r ≃ M.All (chart-occurrences r)
  stages-exact I.home = idEquiv _
  stages-exact (I.hop t r) = ≃-× (tuple-exact t) (stages-exact r)
    ∙ₑ M.append-all (tuple-occurrences t) (chart-occurrences r)

  Code : ∀ {a b} → I.Itinerary a b → C.Values a → Type e
  Code r x = Σ[ rest ∈ R.Words ] M.Can (itinerary-manifest p vs past r x rest)

  -- Reversibility matters here: a manifest is a presentation of the whole
  -- instance, including the actual proof selected at each occurrence.
  encode : ∀ {a b} (r : I.Itinerary a b) (x : C.Values a) → It.Instance r x ≃ Code r x
  encode r x = ≃-× (stages-exact r) (It.P.executable xs)
    ∙ₑ isoToEquiv (iso (λ { (s , rest , c) → rest , s , c })
                        (λ { (rest , s , c) → s , rest , c }) (λ _ → refl) (λ _ → refl))
    ∙ₑ Σ-cong-equiv-snd (λ rest → ≃-× (idEquiv _) (M.exact p vs ((past ++ xs) ++ rest))
      ∙ₑ M.prepend (chart-occurrences r) (G.manifest p vs ((past ++ xs) ++ rest)))
    where xs = Plays.words (I.arrive r x)

  encode-rest : ∀ {a b} (r : I.Itinerary a b) (x : C.Values a) (z : It.Instance r x) →
    fst (equivFun (encode r x) z) ≡ fst (snd z)
  encode-rest r x z = refl

module Along {e f} {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f}
  (grow : ∀ r k v → J r k v → K r k v) {Γ p} (d : T.Formed Γ p) (vs : R.Words)
  (old : Cut.At.C.Env J Γ (R.registers vs)) (new : Cut.At.C.Env K Γ (R.registers vs))
  (past : R.Words) {a b} (r : I.Itinerary a b) (x : C.Values a) where
  module Old = At J d vs old past
  module New = At K d vs new past
  module A = G.Along grow
  demand = itinerary-manifest p vs past r x
  old-code = Old.encode r x
  new-code = New.encode r x

  change : Old.Code r x → New.Code r x
  change (rest , h) = rest , A.map-can (demand rest) h

  promote : Old.It.Instance r x → New.It.Instance r x
  promote z = invEq new-code (change (equivFun old-code z))

  keep-rest : (z : Old.It.Instance r x) → fst (snd (promote z)) ≡ fst (snd z)
  keep-rest z = sym (New.encode-rest r x (promote z))
    ∙ cong fst (secEq new-code (change (equivFun old-code z))) ∙ Old.encode-rest r x z

  code-origins : (y : New.Code r x) → fiber change y ≃ A.Origins (demand (fst y)) (snd y)
  code-origins (rest , h) = isoToEquiv
    (fibers-total (λ s → Old.M.Can (demand s)) (λ s → New.M.Can (demand s))
                  (λ s → A.map-can (demand s))) ∙ₑ A.origin (demand rest) h

  exact-origins : (z : New.It.Instance r x) → let y = equivFun new-code z in
    fiber promote z ≃ A.Origins (demand (fst y)) (snd y)
  exact-origins z =
    Σ-cong-equiv-snd (λ α → congEquiv new-code ∙ₑ
      compPathlEquiv (sym (secEq new-code (change (equivFun old-code α)))))
    ∙ₑ Σ-cong-equiv-fst {B = λ y → change y ≡ equivFun new-code z} old-code
    ∙ₑ code-origins (equivFun new-code z)

  -- A policy may distinguish proofs. If several old instances merge into
  -- one, the policy must agree along each of their specified origin paths.
  -- An empty origin space leaves an unrestricted value for the new case.
  module Policy {w} (P : New.It.Instance r x → Type w)
    (saved : (α : Old.It.Instance r x) → P (promote α)) where
    restrict : ((z : New.It.Instance r x) → P z) → (α : Old.It.Instance r x) → P (promote α)
    restrict policy α = policy (promote α)

    LocalOrigins : New.It.Instance r x → Type _
    LocalOrigins z = let y = equivFun new-code z in A.Origins (demand (fst y)) (snd y)

    private
      Agrees : (z : New.It.Instance r x) → P z → fiber promote z → Type w
      Agrees z v (α , h) = PathP (λ i → P (h (~ i))) v (saved α)

      spread : (s : (z : New.It.Instance r x) → P z) →
        ((α : Old.It.Instance r x) → s (promote α) ≡ saved α) ≃
        ((z : New.It.Instance r x) → (o : fiber promote z) → Agrees z (s z) o)
      spread s = isoToEquiv (iso expand collapse expands collapses)
        where
        motive : (α : Old.It.Instance r x) (z : New.It.Instance r x) → promote α ≡ z → Type w
        motive α z h = Agrees z (s z) (α , h)
        expand : _ → (z : New.It.Instance r x) → (o : fiber promote z) → Agrees z (s z) o
        expand k z (α , h) = path-induction (motive α) (k α) h
        collapse : _ → (α : Old.It.Instance r x) → s (promote α) ≡ saved α
        collapse k α = k (promote α) (α , refl)
        expands : ∀ k → expand (collapse k) ≡ k
        expands k = funExt λ z → funExt λ { (α , h) →
          path-induction (λ z h → expand (collapse k) z (α , h) ≡ k z (α , h))
            (JRefl (motive α) (collapse k α)) h }
        collapses : ∀ k → collapse (expand k) ≡ k
        collapses k = funExt λ α → JRefl (motive α) (k α)

      by-occurrence : (z : New.It.Instance r x) (v : P z) →
        ((o : fiber promote z) → Agrees z v o) ≃
        ((u : LocalOrigins z) → Agrees z v (invEq (exact-origins z) u))
      by-occurrence z v = invEquiv (equivΠ (invEquiv (exact-origins z)) (λ _ → idEquiv _))

    Obligation : New.It.Instance r x → Type _
    Obligation z = Σ[ v ∈ P z ] ((u : LocalOrigins z) → Agrees z v (invEq (exact-origins z) u))

    extensions : fiber restrict saved ≃ ((z : New.It.Instance r x) → Obligation z)
    extensions = Σ-cong-equiv-snd (λ s → invEquiv funExtEquiv ∙ₑ spread s ∙ₑ equivΠCod (λ z → by-occurrence z (s z)))
      ∙ₑ invEquiv Σ-Π-≃

    newborn : (z : New.It.Instance r x) → (LocalOrigins z → ⊥) → Obligation z ≃ P z
    newborn z missing = isoToEquiv (iso fst (λ v → v , λ u → rec (missing u)) (λ _ → refl)
      (λ { (v , h) → cong (v ,_) (funExt (λ u → rec (missing u))) }))

module Discarded where
  p : R.Program
  p = R.read R.RNat (R.yield R.RNat (R.lit 0))

  d : T.Formed [] p
  d = T.readT T.number (T.returnT T.number T.literal)

  x : C.Values 1
  x = 0 C.∷ C.[]

  Before After : ℕ → ℕ → ℕ → Type
  Before _ _ _ = ⊥
  After r k v = (r ≡ 8) × ((k ≡ 13) × (v ≡ 21))

  grow : ∀ r k v → Before r k v → After r k v
  grow _ _ _ = rec

  module A = Along {J = Before} {K = After} grow d [] tt* tt* [] I.discarded x

  -- A real complete execution, reproducible before and after the change.
  module AtBoth (J : ℕ → ℕ → ℕ → Type) where
    module S = I.At J d [] tt* []

    play : S.P.Play
    play = tt* , (0 , tt*) , tt* , tt* , tt*

    future : S.P.Future (0 ∷ [])
    future = [] , play , refl

  module B = AtBoth Before
  module N = AtBoth After

  play-asks-for-no-facts : G.manifest p [] (0 ∷ []) ≡ just []
  play-asks-for-no-facts = refl

  only-strict-debt : A.demand [] ≡ just (R.fact 8 13 21 ∷ [])
  only-strict-debt = refl

  no-longer-completion : (n : ℕ) (ns : R.Words) → A.demand (n ∷ ns) ≡ nothing
  no-longer-completion n ns = refl

  -- Projection drops the checked coordinate. The identical numeric play
  -- already admits the fused chart at the old cut.
  fused : I.Itinerary 1 1
  fused = I.hop (I.flatten I.discarded) I.home

  old-fused : B.S.Instance fused x
  old-fused = ((tt* , tt*) , tt*) , B.future

  new : A.New.It.Instance I.discarded x
  new = invEq A.New.It.discarded-authorization (refl , refl , refl) , N.future

  old-impossible : A.Old.It.Instance I.discarded x → ⊥
  old-impossible z = equivFun A.Old.It.discarded-authorization (fst z)

  no-origin : fiber A.promote new → ⊥
  no-origin origin = old-impossible (fst origin)

  -- Even a witness of the generic occurrencewise origin obligation would
  -- reconstruct a forbidden old staged run.
  no-debt-origin : let y = equivFun A.new-code new in A.A.Origins (A.demand (fst y)) (snd y) → ⊥
  no-debt-origin h = no-origin (invEq (A.exact-origins new) h)
