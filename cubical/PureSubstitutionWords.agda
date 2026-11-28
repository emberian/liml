{-# OPTIONS --cubical --safe --guardedness #-}
module PureSubstitutionWords where

open import Cubical.Foundations.Prelude hiding (Sub; empty; _▷_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_<_; _≤_; ¬m<m; ≤-refl; ≤-trans; <≤-trans; <-weaken; <-wellfounded; <-+-<; <-+k; <-k+; suc-≤-suc)
open import Cubical.Induction.WellFounded using (Acc; acc; WellFounded)
open import Cubical.Tactics.NatSolver using (solveℕ!)
import DependentSyntax

module Words {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F

  private
    variable
      C D G H : Type ℓ

  -- A cons binds a term with the precise type supplied by its environment.
  -- Only the outer identity/composition structure is being completed here.
  data Atom : (D G : Type ℓ) → (D → G) → Type (ℓ-suc ℓ) where
    drop : Atom G Unit* (λ _ → tt*)
    project : {A : Fam G} → Atom (Σ G A) G fst
    extendBy : {A : Fam G} {s : D → G} {v : (d : D) → A (s d)} →
      Sub D G s → Tm D (λ d → A (s d)) v → Atom D (Σ G A) (λ d → s d , v d)

  emit : {s : D → G} → Atom D G s → Sub D G s
  emit drop = forget
  emit project = wk
  emit (extendBy σ t) = cons σ t

  data Word : (D G : Type ℓ) → (D → G) → Type (ℓ-suc ℓ) where
    nil : Word G G (λ g → g)
    _▷_ : {s : G → H} {r : D → G} → Atom G H s → Word D G r →
          Word D H (λ d → s (r d))
  infixr 6 _▷_

  join : {s : G → H} {r : D → G} → Word G H s → Word D G r → Word D H (λ d → s (r d))
  join nil v = v
  join (a ▷ w) v = a ▷ join w v

  join-unit : {s : D → G} (w : Word D G s) → join w nil ≡ w
  join-unit nil = refl
  join-unit (a ▷ w) = cong (a ▷_) (join-unit w)

  join-assoc : {s : G → H} {r : D → G} {q : C → D}
    (u : Word G H s) (v : Word D G r) (w : Word C D q) →
    join (join u v) w ≡ join u (join v w)
  join-assoc nil v w = refl
  join-assoc (a ▷ u) v w = cong (a ▷_) (join-assoc u v w)

  word : {s : D → G} → Sub D G s → Word D G s
  word ident = nil
  word forget = drop ▷ nil
  word wk = project ▷ nil
  word (cons σ t) = extendBy σ t ▷ nil
  word (after σ τ) = join (word σ) (word τ)

  readback : {s : D → G} → Word D G s → Sub D G s
  readback nil = ident
  readback (a ▷ nil) = emit a
  readback (a ▷ b ▷ w) = after (emit a) (readback (b ▷ w))

  word-emit : {s : D → G} (a : Atom D G s) → word (emit a) ≡ (a ▷ nil)
  word-emit drop = refl
  word-emit project = refl
  word-emit (extendBy σ t) = refl

  word-readback : {s : D → G} (w : Word D G s) → word (readback w) ≡ w
  word-readback nil = refl
  word-readback (a ▷ nil) = word-emit a
  word-readback (a ▷ b ▷ w) = cong₂ join (word-emit a) (word-readback (b ▷ w))

  data CatEq : {D G : Type ℓ} {s : D → G} (σ τ : Sub D G s) → Type (ℓ-suc ℓ) where
    eq-id : {s : D → G} (σ : Sub D G s) → CatEq σ σ
    eq-inv : {s : D → G} {σ τ : Sub D G s} → CatEq σ τ → CatEq τ σ
    eq-seq : {s : D → G} {σ τ υ : Sub D G s} → CatEq σ τ → CatEq τ υ → CatEq σ υ
    id-left : {s : D → G} (σ : Sub D G s) → CatEq (after ident σ) σ
    id-right : {s : D → G} (σ : Sub D G s) → CatEq (after σ ident) σ
    reassoc : {s : G → H} {r : D → G} {q : C → D}
      (σ : Sub G H s) (τ : Sub D G r) (υ : Sub C D q) →
      CatEq (after (after σ τ) υ) (after σ (after τ υ))
    congr-after : {s : G → H} {r : D → G} {σ σ' : Sub G H s} {τ τ' : Sub D G r} →
      CatEq σ σ' → CatEq τ τ' → CatEq (after σ τ) (after σ' τ')

  respects-word : {s : D → G} {σ τ : Sub D G s} → CatEq σ τ → word σ ≡ word τ
  respects-word (eq-id _) = refl
  respects-word (eq-inv p) = sym (respects-word p)
  respects-word (eq-seq p q) = respects-word p ∙ respects-word q
  respects-word (id-left _) = refl
  respects-word (id-right σ) = join-unit (word σ)
  respects-word (reassoc σ τ υ) = join-assoc (word σ) (word τ) (word υ)
  respects-word (congr-after p q) = cong₂ join (respects-word p) (respects-word q)

  -- The three oriented category laws may fire at either argument of an
  -- outer composition. The target of readback contains no trailing identity.
  data Step : {D G : Type ℓ} {s : D → G} (σ τ : Sub D G s) → Type (ℓ-suc ℓ) where
    remove-left : {s : D → G} (σ : Sub D G s) → Step (after ident σ) σ
    remove-right : {s : D → G} (σ : Sub D G s) → Step (after σ ident) σ
    rotate : {s : G → H} {r : D → G} {q : C → D}
      (σ : Sub G H s) (τ : Sub D G r) (υ : Sub C D q) →
      Step (after (after σ τ) υ) (after σ (after τ υ))
    outer-step : {s : G → H} {r : D → G} {σ σ' : Sub G H s} →
      Step σ σ' → (τ : Sub D G r) → Step (after σ τ) (after σ' τ)
    inner-step : {s : G → H} {r : D → G} {τ τ' : Sub D G r} →
      (σ : Sub G H s) → Step τ τ' → Step (after σ τ) (after σ τ')

  -- Count a left subtree twice, since a right rotation moves one copy of
  -- that subtree out of a left-child position. The constant also charges
  -- for identities. Every permitted reduction order therefore terminates.
  private
    rank-after : ℕ → ℕ → ℕ
    rank-after a b = suc ((a + a) + b)

    rank : {s : D → G} → Sub D G s → ℕ
    rank ident = 0
    rank forget = 0
    rank wk = 0
    rank (cons σ t) = 0
    rank (after σ τ) = rank-after (rank σ) (rank τ)

    remove-right-decreases : (a : ℕ) → a < rank-after a 0
    remove-right-decreases a = a , solveℕ!

    rotation-decreases : (a b c : ℕ) →
      rank-after a (rank-after b c) < rank-after (rank-after a b) c
    rotation-decreases a b c = (a + a) , solveℕ!

    decreases : {s : D → G} {σ τ : Sub D G s} → Step σ τ → rank τ < rank σ
    decreases (remove-left σ) = 0 , refl
    decreases (remove-right σ) = remove-right-decreases (rank σ)
    decreases (rotate σ τ υ) = rotation-decreases (rank σ) (rank τ) (rank υ)
    decreases (outer-step p τ) = suc-≤-suc (<-+k (<-+-< (decreases p) (decreases p)))
    decreases (inner-step σ p) = suc-≤-suc (<-k+ (decreases p))

    descend : {s : D → G} (σ : Sub D G s) → Acc _<_ (rank σ) → Acc (λ τ ρ → Step ρ τ) σ
    descend σ (acc h) = acc (λ τ p → descend τ (h (rank τ) (decreases p)))

  strongly-normalizing : {s : D → G} → WellFounded (λ (τ σ : Sub D G s) → Step σ τ)
  strongly-normalizing σ = descend σ (<-wellfounded (rank σ))

  data Steps {D G : Type ℓ} {s : D → G} : Sub D G s → Sub D G s → Type (ℓ-suc ℓ) where
    done : {σ : Sub D G s} → Steps σ σ
    _next_ : {σ τ υ : Sub D G s} → Step σ τ → Steps τ υ → Steps σ υ
  infixr 4 _next_

  continue : {s : D → G} {σ τ υ : Sub D G s} → Steps σ τ → Steps τ υ → Steps σ υ
  continue done q = q
  continue (p next ps) q = p next continue ps q

  under-outer : {s : G → H} {r : D → G} {σ σ' : Sub G H s} →
    Steps σ σ' → (τ : Sub D G r) → Steps (after σ τ) (after σ' τ)
  under-outer done τ = done
  under-outer (p next ps) τ = outer-step p τ next under-outer ps τ

  under-inner : {s : G → H} {r : D → G} {τ τ' : Sub D G r} →
    (σ : Sub G H s) → Steps τ τ' → Steps (after σ τ) (after σ τ')
  under-inner σ done = done
  under-inner σ (p next ps) = inner-step σ p next under-inner σ ps

  step-equation : {s : D → G} {σ τ : Sub D G s} → Step σ τ → CatEq σ τ
  step-equation (remove-left σ) = id-left σ
  step-equation (remove-right σ) = id-right σ
  step-equation (rotate σ τ υ) = reassoc σ τ υ
  step-equation (outer-step p τ) = congr-after (step-equation p) (eq-id τ)
  step-equation (inner-step σ p) = congr-after (eq-id σ) (step-equation p)

  steps-equation : {s : D → G} {σ τ : Sub D G s} → Steps σ τ → CatEq σ τ
  steps-equation done = eq-id _
  steps-equation (p next ps) = eq-seq (step-equation p) (steps-equation ps)

  join-readback : {s : G → H} {r : D → G} (u : Word G H s) (v : Word D G r) →
    Steps (after (readback u) (readback v)) (readback (join u v))
  join-readback nil v = remove-left (readback v) next done
  join-readback (a ▷ nil) nil = remove-right (emit a) next done
  join-readback (a ▷ nil) (b ▷ v) = done
  join-readback (a ▷ b ▷ u) v = rotate (emit a) (readback (b ▷ u)) (readback v)
    next under-inner (emit a) (join-readback (b ▷ u) v)

  normalize-steps : {s : D → G} (σ : Sub D G s) → Steps σ (readback (word σ))
  normalize-steps ident = done
  normalize-steps forget = done
  normalize-steps wk = done
  normalize-steps (cons σ t) = done
  normalize-steps (after σ τ) =
    continue (under-outer (normalize-steps σ) τ)
      (continue (under-inner (readback (word σ)) (normalize-steps τ))
                (join-readback (word σ) (word τ)))

  normalize-sub : {s : D → G} (σ : Sub D G s) → CatEq σ (readback (word σ))
  normalize-sub σ = steps-equation (normalize-steps σ)

  -- Any reduction sequence from σ has a further directed reduction to
  -- exactly the computed representative of σ. Apply to both sides of a peak.
  complete-reduction : {s : D → G} {σ τ : Sub D G s} →
    Steps σ τ → Steps τ (readback (word σ))
  complete-reduction {τ = τ} p =
    subst (λ w → Steps τ (readback w)) (sym (respects-word (steps-equation p))) (normalize-steps τ)

  private
    nonincreasing : {s : D → G} {σ τ : Sub D G s} → Steps σ τ → rank τ ≤ rank σ
    nonincreasing done = ≤-refl
    nonincreasing (p next ps) = ≤-trans (nonincreasing ps) (<-weaken (decreases p))

  irreducible-readback : {s : D → G} (w : Word D G s) {τ : Sub D G s} →
    Step (readback w) τ → ⊥
  irreducible-readback w {τ} p = ¬m<m (<≤-trans (decreases p) (nonincreasing back))
    where
    back : Steps τ (readback w)
    back = subst (λ v → Steps τ (readback v)) (word-readback w)
                 (complete-reduction (p next done))

  word-complete : {s : D → G} {σ τ : Sub D G s} → word σ ≡ word τ → CatEq σ τ
  word-complete {σ = σ} {τ} p =
    eq-seq (subst (λ w → CatEq σ (readback w)) p (normalize-sub σ))
           (eq-inv (normalize-sub τ))
