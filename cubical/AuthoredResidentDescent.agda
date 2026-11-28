{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no; ¬_)
import AuthoredResidentSyntax as F
import AuthoredResidentWords as W
import AuthoredFiniteInput as I
import AuthoredResidentElaboration as E
import AuthoredResidentRegrading as Grade
import AuthoredResidentProgramPaths as Paths
import AuthoredResponseTree as T
import AuthoredReceiptReadout as Read
import AuthoredResidentBehavior as B
import AuthoredEnvironmentChart as Chart
import InternalOperationResident as Resident
import ScopedOperationSource as Lex

private module Public = B.Readback (λ z → Read.read {z})

run : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → Resident.Example.P.Program Resident.Example.M.Receipt w
run t γ w = Lex.compile (E.Submission.source t γ w)

-- This equation concerns paths of the whole primitive request tree and its
-- dependent receipts. It quantifies over both starting cuts.
module Along {n m : ℕ} (σ : F.Subst n m) (target : F.Producer m) where

  Fiber : F.Env n → Type
  Fiber η = Σ[ δ ∈ F.Env m ] F.pull σ δ ≡ η

  Factors : Type
  Factors = Σ[ q ∈ F.Producer n ] Paths.Paths (F.producer-sub σ q) target

  Fiberwise : Type
  Fiberwise = (δ ε : F.Env m) → F.pull σ δ ≡ F.pull σ ε → (w : Bool) →
    run target δ w ≡ run target ε w

  necessary : Factors → Fiberwise
  necessary (q , eq) δ ε e w =
    sym (eq δ w) ∙ Grade.submission-splice σ q δ w ∙
    cong (λ η → run q η w) e ∙ sym (Grade.submission-splice σ q ε w) ∙ eq ε w

  -- Both environments belong to the original target producer. A collision
  -- records the cut and physical replies where their running trees differ.
  record Collision : Type where
    constructor clash
    field
      first second : F.Env m
      identified : F.pull σ first ≡ F.pull σ second
      cut : Bool
      replies : T.Word
      distinguishes : ¬ (B.Submitted.observe target first cut replies ≡ B.Submitted.observe target second cut replies)

  refutes : Collision → ¬ Fiberwise
  refutes (clash δ ε e w word bad) same =
    bad (cong (λ t → Public.run t word) (same δ ε e w))

  forbids : Collision → ¬ Factors
  forbids c factor = refutes c (necessary factor)

  module WithDefault (fallback : F.Producer n) where
    private
      -- Freeze only the free lexical variables. Physical answers and the
      -- call-time variables bound inside a published method remain live.
      frozen : F.Env m → F.Producer n
      frozen δ = F.producer-sub (Chart.constant δ) target

      frozen-at : (δ : F.Env m) (η : F.Env n) (w : Bool) → run (frozen δ) η w ≡ run target δ w
      frozen-at δ η w = Grade.submission-splice (Chart.constant δ) target η w

      select : ∀ η → Dec (Fiber η) → F.Producer n
      select η (yes (δ , _)) = frozen δ
      select η (no _) = fallback

      leaf : F.Env n → F.Producer n
      leaf η = select η (Chart.locate σ η)

    source : F.Producer n
    source = Chart.case-source leaf

    packet : W.Words
    packet = W.Producer.encode n source

    receives : W.Producer.decode n packet ≡ just source
    receives = W.Producer.round n source

    private
      -- For an occupied cell, the chosen representative reconstructs the
      -- source regardless of whether the other members of the fiber agree.
      representative : (δ : F.Env m) (s : Dec (Fiber (F.pull σ δ))) →
        Σ[ ε ∈ F.Env m ] (F.pull σ ε ≡ F.pull σ δ) ×
          ((w : Bool) → run (select (F.pull σ δ) s) (F.pull σ δ) w ≡ run target ε w)
      representative δ (yes (ε , e)) = ε , e , frozen-at ε (F.pull σ δ)
      representative δ (no missing) = rec (missing (δ , refl))

    represents : (δ : F.Env m) → Σ[ ε ∈ F.Env m ] (F.pull σ ε ≡ F.pull σ δ) ×
      ((w : Bool) → run (F.producer-sub σ source) δ w ≡ run target ε w)
    represents δ = ε , e , λ w → Grade.submission-splice σ source δ w ∙
      Chart.case-source-exact leaf (F.pull σ δ) w ∙ at w
      where
      rep = representative δ (Chart.locate σ (F.pull σ δ))
      ε = fst rep
      e = fst (snd rep)
      at = snd (snd rep)

    on-image : Fiberwise → Paths.Paths (F.producer-sub σ source) target
    on-image agrees δ w = end w ∙ agrees ε δ e w
      where
      rep = represents δ
      ε = fst rep
      e = fst (snd rep)
      end = snd (snd rep)

    sufficient : Fiberwise → Factors
    sufficient agrees = source , on-image agrees

    off-image : (η : F.Env n) → (¬ Fiber η) → (w : Bool) → run source η w ≡ run fallback η w
    off-image η missing w = Chart.case-source-exact leaf η w ∙ blank (Chart.locate σ η)
      where
      blank : (s : Dec (Fiber η)) → run (select η s) η w ≡ run fallback η w
      blank (yes at) = rec (missing at)
      blank (no _) = refl

    private
      diagnose : B.Ambient.Counter (F.producer-sub σ source) target → Collision
      diagnose (δ , w , word , bad) = clash ε δ e w word λ eq → bad
        (sym (B.Submitted.exact (F.producer-sub σ source) δ w word) ∙
         cong (λ t → Public.run t word) (end w) ∙ eq ∙ B.Submitted.exact target δ w word)
        where
        rep = represents δ
        ε = fst rep
        e = fst (snd rep)
        end = snd (snd rep)

    -- One comparison checks the synthesized program against the submitted
    -- target. Its negative result excludes every possible source program.
    synthesize : Factors ⊎ Collision
    synthesize with Paths.compare (F.producer-sub σ source) target
    ... | inl accepted = inl (source , accepted)
    ... | inr disputed = inr (diagnose disputed)

    decide : Dec Factors
    decide with synthesize
    ... | inl factor = yes factor
    ... | inr c = no (forbids c)

-- Project away a Boolean input. Both alternatives below exhibit two
-- genuinely different private environments over the same public cell.
module HiddenBit where
  forget : F.Subst 0 1
  forget ()

  off on : F.Env 1
  off = F.push false I.emptyEnv
  on  = F.push true I.emptyEnv

  fiber : F.pull forget off ≡ F.pull forget on
  fiber = funExt λ ()

  -- The chosen bit is still readable by a client with the descriptor
  -- pinned, but the two dependent *ambient receipts* are path connected.
  by-badge : F.Producer 1
  by-badge = Chart.case-source (λ δ → B.Badge.source (δ F.here))

  module Badge = Along forget by-badge

  badge-factor : Badge.Factors
  badge-factor = B.Badge.source false , λ δ w → same (δ F.here) δ w ∙
    sym (Chart.case-source-exact (λ η → B.Badge.source (η F.here)) δ w)
    where
    same : (b : Bool) (δ : F.Env 1) (w : Bool) → run (B.Badge.source false) δ w ≡ run (B.Badge.source b) δ w
    same false δ w = refl
    same true δ w = Paths.badge-programs-equal δ w

  pinned-separates : ∀ w → ¬ (B.Pinned.observe by-badge off w ((false , false) ∷ []) ≡
                             B.Pinned.observe by-badge on w ((false , false) ∷ []))
  pinned-separates w = snd (snd (snd (B.Badge.distinguishes w)))

  -- Here the projected-away bit changes the very first wire tag. Waiting
  -- for a reply is unnecessary; the quiet transcript suffices at this cut.
  by-question : F.Producer 1
  by-question = F.askP (F.wire (F.lit false) (F.lit false) (F.ref F.here)) (B.Badge.source false)

  module Question = Along forget by-question

  private
    tag : ∀ {l} {L : Type l} → T.Observation Resident.Example.Wire L → Bool
    tag (T.question c) = snd (snd c)
    tag _ = false

  first-question : Question.Collision
  first-question = Question.clash off on fiber false [] λ eq → false≢true
    (cong tag (sym (B.Submitted.exact by-question off false []) ∙ eq ∙ B.Submitted.exact by-question on false []))

  no-question-factor : ¬ Question.Factors
  no-question-factor = Question.forbids first-question
