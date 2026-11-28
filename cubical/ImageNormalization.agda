{-# OPTIONS --cubical --safe --guardedness #-}
module ImageNormalization where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Nat.Base using (suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; suc-≤-suc; ≤-+-≤; ≤-refl; ≤-trans;
  ≤SumLeft; ≤SumRight; ≤-suc; ¬m<m; ≤<-trans)
open import Cubical.Data.Empty.Base as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Induction.WellFounded using (Acc; acc)
import ClockWords
import ImageTermination
import PresentedImage

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module P = PresentedImage.At X F gate
  module M = P.M

  -- Only the two literal constructors trigger a Step β rule. For example
  -- inst trueT ident is an open pure expression with the same denotation,
  -- but it has no Boolean-branch contraction in this presentation.
  literal : ∀ {G A t} → M.Tm G A t → Maybe Bool
  literal M.trueT = just true
  literal M.falseT = just false
  literal _ = nothing

  module Scope {G : Type ℓ} (Γ : M.Con G) (x : G → X) (A : X → Type ℓ) where
    open P.Scope Γ x A

    select : ∀ {v} → Guard v → Maybe Bool → Raw → Raw → Raw
    select c nothing a b = branch c a b
    select c (just true) a b = a
    select c (just false) a b = b

    data _↠_ : Raw → Raw → Type (ℓ-suc ℓ) where
      stop : ∀ {a} → a ↠ a
      thenStep : ∀ {a b c} → Step a b → b ↠ c → a ↠ c

    module Words = ClockWords.At.In X F gate Γ x A

    -- The compiler consumes the actual chosen schedule, retaining an idle
    -- for a root step and the indicated port action for each descended step.
    schedule : ∀ {a b} → a ↠ b → Words.Word a b
    schedule stop = Words.done
    schedule (thenStep s p) = Words.forth s (schedule p)

    follow : ∀ {a b c} → a ↠ b → b ↠ c → a ↠ c
    follow stop r = r
    follow (thenStep s t) r = thenStep s (follow t r)

    in-left : ∀ {v a a'} (c : Guard v) → a ↠ a' → (b : Raw) → branch c a b ↠ branch c a' b
    in-left c stop b = stop
    in-left c (thenStep s p) b = thenStep (left c s b) (in-left c p b)

    in-right : ∀ {v b b'} (c : Guard v) (a : Raw) → b ↠ b' → branch c a b ↠ branch c a b'
    in-right c a stop = stop
    in-right c a (thenStep s p) = thenStep (right c a s) (in-right c a p)

    module T = ImageTermination.At.In X F gate Γ x A

    Irreducible : Raw → Type (ℓ-suc ℓ)
    Irreducible a = ∀ {b} → Step a b → ⊥

    Result : Raw → Type (ℓ-suc ℓ)
    Result a = Σ Raw (λ b → (a ↠ b) × Irreducible b)

    Next : Raw → Type (ℓ-suc ℓ)
    Next a = Σ Raw (Step a) ⊎ Irreducible a

    first-choice : (a : Raw) → Result a → Next a
    first-choice a (_ , stop , normal) = inr normal
    first-choice a (_ , thenStep s _ , _) = inl (_ , s)

    fixed-trace : ∀ {a b} → a ↠ b → Irreducible a → a ≡ b
    fixed-trace stop normal = refl
    fixed-trace (thenStep s _) normal = Empty.rec (normal s)

    -- Any head selection that supplies a genuine next step or a certificate
    -- of irreducibility computes an actual normal endpoint. It may choose
    -- either arm first; each choice is retained in the returned reduction.
    with-selection : ((a : Raw) → Next a) → (a : Raw) → Result a
    with-selection decide a = go a (T.strong-normalization a)
      where
      go : (a : Raw) → Acc T.Reduct a → Result a
      go a (acc below) with decide a
      ... | inr irreducible = a , stop , irreducible
      ... | inl (b , s) with go b (below b s)
      ... | z , trace , normal = z , thenStep s trace , normal

    -- Strong normalization gives double-negated existence without a redex
    -- selector. This statement makes no decidability assumption on the
    -- arbitrary semantic families admitted by the source language.
    unavoidable : (a : Raw) → (Result a → ⊥) → ⊥
    unavoidable a = go a (T.strong-normalization a)
      where
      go : (a : Raw) → Acc T.Reduct a → (Result a → ⊥) → ⊥
      go a (acc below) refute = refute (a , stop , λ {b} s →
        go b (below b s) (λ { (z , trace , normal) → refute (z , thenStep s trace , normal) }))

    Guards = Σ (G → M.Flag) Guard

    lit : Bool → Guards
    lit true = _ , M.trueT
    lit false = _ , M.falseT

    tree : Guards → Raw → Raw → Raw
    tree (_ , c) = branch c

    head-proof : ∀ {v} (c : Guard v) → Maybe Bool → Type (ℓ-suc ℓ)
    head-proof c nothing = Unit*
    head-proof {v} c (just b) = (v , c) ≡ lit b

    record Classifier : Type (ℓ-suc ℓ) where
      field
        classify : Guards → Maybe Bool
        on-true : classify (lit true) ≡ just true
        on-false : classify (lit false) ≡ just false

    constructorTag : Classifier
    Classifier.classify constructorTag h = literal (snd h)
    Classifier.on-true constructorTag = refl
    Classifier.on-false constructorTag = refl

    module Normalize (policy : Classifier) where
      open Classifier policy

      nf : Raw → Raw
      nf b@(M.finish _) = b
      nf b@(M.demand _ _ _ _) = b
      nf (M.choose c f) = select c (classify (_ , c)) (nf (f true)) (nf (f false))

      -- If a head is contracted, the certificate places this very scoped
      -- guard at the literal in the fiber of typed Boolean expressions.
      -- A tag of a type-transported term alone need not supply this path.
      Authored : Raw → Type (ℓ-suc ℓ)
      Authored (M.finish _) = Unit*
      Authored (M.demand _ _ _ _) = Unit*
      Authored (M.choose c f) = head-proof c (classify (_ , c)) ×
                      (Authored (f true) × Authored (f false))

      -- Local builders discharge certificates as the source is assembled.
      -- In particular, a client need not compare raw residents for equality.
      Checked = Σ Raw Authored

      checked-literal : (b : Bool) → Checked → Checked → Checked
      checked-literal true (a , u) (b , v) = branch M.trueT a b ,
        subst (head-proof M.trueT) (sym on-true) refl , u , v
      checked-literal false (a , u) (b , v) = branch M.falseT a b ,
        subst (head-proof M.falseT) (sym on-false) refl , u , v

      checked-open : (h : Guards) → classify h ≡ nothing → Checked → Checked → Checked
      checked-open h neutral (a , u) (b , v) = tree h a b ,
        subst (head-proof (snd h)) (sym neutral) tt* , u , v

      contract : (h : Guards) (d : Maybe Bool) → head-proof (snd h) d →
                 (a b : Raw) → tree h a b ↠ select (snd h) d a b
      contract h nothing _ a b = stop
      contract h (just true) p a b =
        subst (λ k → tree k a b ↠ a) (sym p) (thenStep (β-true a b) stop)
      contract h (just false) p a b =
        subst (λ k → tree k a b ↠ b) (sym p) (thenStep (β-false a b) stop)

      normalization : (a : Raw) → Authored a → a ↠ nf a
      normalization (M.finish _) _ = stop
      normalization (M.demand _ _ _ _) _ = stop
      normalization (M.choose c f) (w , u , v) =
        subst (λ start → start ↠ nf (M.choose c f)) (cong (M.choose c) (funExt (λ { true → refl ; false → refl })))
          (follow (in-left c (normalization (f true) u) (f false))
           (follow (in-right c (nf (f true)) (normalization (f false) v))
                   (contract (_ , c) (classify (_ , c)) w (nf (f true)) (nf (f false)))))

      -- The eager schedule above reduces even arms an enclosing beta will
      -- discard. This second schedule contracts a known literal first. Both
      -- land at the same normal resident, with independent trace evidence.
      root-first : (h : Guards) (d : Maybe Bool) → head-proof (snd h) d →
                   (a b : Raw) → a ↠ nf a → b ↠ nf b →
                   tree h a b ↠ select (snd h) d (nf a) (nf b)
      root-first h nothing _ a b left-trace right-trace =
        follow (in-left (snd h) left-trace b) (in-right (snd h) (nf a) right-trace)
      root-first h (just true) p a b left-trace right-trace =
        follow (contract h (just true) p a b) left-trace
      root-first h (just false) p a b left-trace right-trace =
        follow (contract h (just false) p a b) right-trace

      outer-normalization : (a : Raw) → Authored a → a ↠ nf a
      outer-normalization (M.finish _) _ = stop
      outer-normalization (M.demand _ _ _ _) _ = stop
      outer-normalization (M.choose c f) (w , u , v) =
        subst (λ start → start ↠ nf (M.choose c f))
              (cong (M.choose c) (funExt (λ { true → refl ; false → refl })))
              (root-first (_ , c) (classify (_ , c)) w (f true) (f false)
                          (outer-normalization (f true) u) (outer-normalization (f false) v))

      normalize-select : ∀ {v} (c : Guard v) (m : Maybe Bool) → classify (_ , c) ≡ m →
                         (a b : Raw) → nf a ≡ a → nf b ≡ b →
                         nf (select c m a b) ≡ select c m a b
      normalize-select c nothing e a b pa pb i = select c (e i) (pa i) (pb i)
      normalize-select c (just true) e a b pa pb = pa
      normalize-select c (just false) e a b pa pb = pb

      idempotent : (a : Raw) → nf (nf a) ≡ nf a
      idempotent (M.finish _) = refl
      idempotent (M.demand _ _ _ _) = refl
      idempotent (M.choose c f) = normalize-select c (classify (_ , c)) refl _ _
                                      (idempotent (f true)) (idempotent (f false))

      preserves : ∀ {a b} → Step a b → nf a ≡ nf b
      preserves (β-true a b) = cong (λ t → select M.trueT t (nf a) (nf b)) on-true
      preserves (β-false a b) = cong (λ t → select M.falseT t (nf a) (nf b)) on-false
      preserves (left c s b) i = select c (classify (_ , c)) (preserves s i) (nf b)
      preserves (right c a s) i = select c (classify (_ , c)) (nf a) (preserves s i)

      preserves-certificate : ∀ {a b} → Step a b → Authored a → Authored b
      preserves-certificate (β-true a b) (_ , u , _) = u
      preserves-certificate (β-false a b) (_ , _ , v) = v
      preserves-certificate (left c s b) (w , u , v) = w , preserves-certificate s u , v
      preserves-certificate (right c a t) (w , u , v) = w , u , preserves-certificate t v

      carries-certificate : ∀ {a b} → a ↠ b → Authored a → Authored b
      carries-certificate stop cert = cert
      carries-certificate (thenStep s p) cert = carries-certificate p (preserves-certificate s cert)

      select-weight : ∀ {v} (c : Guard v) (d : Maybe Bool) (a b : Raw) →
                      T.weight (select c d a b) ≤ suc (T.weight a + T.weight b)
      select-weight c nothing a b = ≤-refl
      select-weight c (just true) a b = ≤-suc (≤SumLeft {k = T.weight b})
      select-weight c (just false) a b = ≤-suc (≤SumRight {k = T.weight a})

      nonincreasing : (a : Raw) → T.weight (nf a) ≤ T.weight a
      nonincreasing (M.finish _) = ≤-refl
      nonincreasing (M.demand _ _ _ _) = ≤-refl
      nonincreasing (M.choose c f) = ≤-trans (select-weight c (classify (_ , c)) _ _)
        (suc-≤-suc (≤-+-≤ (nonincreasing (f true)) (nonincreasing (f false))))

      irreducible : (a : Raw) → Irreducible (nf a)
      irreducible a {b} step = ¬m<m (≤<-trans
        (subst (λ k → k ≤ T.weight b) (cong T.weight (sym (preserves step) ∙ idempotent a))
               (nonincreasing b))
        (T.decreases step))

      normal-form : (a : Raw) → Authored a → Result a
      normal-form a certificate = nf a , normalization a certificate , irreducible a

      preserves-trace : ∀ {a b} → a ↠ b → nf a ≡ nf b
      preserves-trace stop = refl
      preserves-trace (thenStep s p) = preserves s ∙ preserves-trace p

      -- Every divergence from an authored cut can continue to this same
      -- endpoint by genuine steps. The joining traces can have different
      -- clock actions in the higher presentation.
      join-at-normal : ∀ {a b} → Authored a → a ↠ b → b ↠ nf a
      join-at-normal {b = b} cert p =
        subst (b ↠_) (sym (preserves-trace p)) (normalization b (carries-certificate p cert))

      unique-endpoint : ∀ {a b} → Authored a → a ↠ b → Irreducible b → b ≡ nf a
      unique-endpoint cert p = fixed-trace (join-at-normal cert p)

      paths : ∀ {a b} → a ↠ b → node a ≡ node b
      paths p = Words.route (schedule p)

      compiled-clock : ∀ {a b} (p : a ↠ b) (axis initial : Bool) →
        Words.observe (paths p) axis initial ≡ Words.wire-port initial (Words.trace (schedule p) axis)
      compiled-clock p = Words.wire-port-correct (schedule p)

      methods : Methods (λ _ → Raw)
      Methods.point methods = nf
      Methods.stepPath methods s = preserves s
      Methods.exchange methods c s t i j = select c (classify (_ , c)) (preserves s i) (preserves t j)

      readback : Form → Raw
      readback = eliminate methods

      reflect : ∀ {a b} → Authored a → Authored b → nf a ≡ nf b → node a ≡ node b
      reflect {a} {b} u v p = paths (normalization a u) ∙ cong node p ∙ sym (paths (normalization b v))

      components : (a b : Raw) → Authored a → Authored b →
                ∥ node a ≡ node b ∥₁ ≃ ∥ nf a ≡ nf b ∥₁
      components a b u v = isoToEquiv (iso (PT.map (cong readback)) (PT.map (reflect u v))
                                          (λ _ → squash₁ _ _) (λ _ → squash₁ _ _))

      all-bodies : ((h : Guards) → head-proof (snd h) (classify h)) → (a : Raw) → Authored a
      all-bodies classify-sound (M.finish _) = tt*
      all-bodies classify-sound (M.demand _ _ _ _) = tt*
      all-bodies classify-sound (M.choose c f) = classify-sound (_ , c) ,
             all-bodies classify-sound (f true) , all-bodies classify-sound (f false)
