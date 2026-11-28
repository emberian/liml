{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionFeedbackCausal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)

private variable ℓ : Level

Section : (ℕ → Type ℓ) → Type ℓ
Section A = (n : ℕ) → A n

-- A port at tick n may have a different type from every earlier port.
-- A step receives precisely the n earlier values in chronological order.
History : (ℕ → Type ℓ) → ℕ → Type ℓ
History A zero = Unit*
History A (suc n) = History A n × A n

prefix : {A : ℕ → Type ℓ} → Section A → (n : ℕ) → History A n
prefix x zero = tt*
prefix x (suc n) = prefix x n , x n

Step : (ℕ → Type ℓ) → Type ℓ
Step A = (n : ℕ) → History A n → A n

induce : {A : ℕ → Type ℓ} → Step A → Section A → Section A
induce α x n = α n (prefix x n)

Fixed : {A : ℕ → Type ℓ} → (Section A → Section A) → Type ℓ
Fixed F = Σ[ x ∈ _ ] ((n : ℕ) → F x n ≡ x n)

module Build {A : ℕ → Type ℓ} (α : Step A) where
  history : (n : ℕ) → History A n
  history zero = tt*
  history (suc n) = history n , α n (history n)

  solution : Section A
  solution n = α n (history n)

  accumulated : (n : ℕ) → prefix solution n ≡ history n
  accumulated zero = refl
  accumulated (suc n) i = accumulated n i , solution n

  center : Fixed (induce α)
  center = solution , λ n → cong (α n) (accumulated n)

-- Interpolate two solutions and their evidence a tick at a time. At each
-- intermediate history the pair (output, proof of the output equation)
-- is a singleton, even when the type of outputs has nontrivial loop spaces.
module Compare {A : ℕ → Type ℓ} (α : Step A) (l r : Fixed (induce α)) where
  private
    x = fst l
    y = fst r

  historyPath : (n : ℕ) → prefix x n ≡ prefix y n
  tickPath : (n : ℕ) → PathP (λ i → singl (α n (historyPath n i)))
                        (x n , snd l n) (y n , snd r n)

  historyPath zero = refl
  historyPath (suc n) i = historyPath n i , fst (tickPath n i)
  tickPath n = isProp→PathP (λ _ → isPropSingl) _ _

  streamPath : x ≡ y
  streamPath i n = fst (tickPath n i)

  -- Recomputing the prefix of the interpolated stream yields the path of
  -- prefixes above, relative to both endpoints. This square also transports
  -- the equation proofs; equating only the underlying streams would lose it.
  prefixSquare : (n : ℕ) → (λ i → prefix (streamPath i) n) ≡ historyPath n
  prefixSquare zero = refl
  prefixSquare (suc n) j i = prefixSquare n j i , fst (tickPath n i)

  tickSquare : (n : ℕ) → PathP (λ i → induce α (streamPath i) n ≡ streamPath i n)
                                   (snd l n) (snd r n)
  tickSquare n = subst (λ h → PathP (λ i → α n (h i) ≡ streamPath i n) (snd l n) (snd r n))
                       (sym (prefixSquare n)) (λ i → snd (tickPath n i))

  solutionsPath : l ≡ r
  solutionsPath i = streamPath i , λ n → tickSquare n i

fixedContract : {A : ℕ → Type ℓ} (α : Step A) → isContr (Fixed (induce α))
fixedContract α = Build.center α , Compare.solutionsPath α (Build.center α)

open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Equiv.Fiberwise using (recognizeId)

-- A proposed run may fail the feedback equation at just one observed
-- prefix. Its complete family of local equation witnesses classifies the
-- entire space of paths from the canonical run, including higher paths.
runPath : {A : ℕ → Type ℓ} (α : Step A) (x : Section A)
        → (Build.solution α ≡ x) ≃ ((n : ℕ) → α n (prefix x n) ≡ x n)
runPath α = recognizeId (λ x → (n : ℕ) → α n (prefix x n) ≡ x n)
                        (snd (Build.center α)) (fixedContract α)

-- The two environments may expose different types at each tick. To carry
-- a particular closed-loop run through a change of observation, it suffices
-- to establish the displayed square at the prefixes of that run.
mapRun : ∀ {a b} {A : ℕ → Type a} {B : ℕ → Type b}
       → ((n : ℕ) → A n → B n) → Section A → Section B
mapRun f x n = f n (x n)

mapFeedback : ∀ {a b} {A : ℕ → Type a} {B : ℕ → Type b}
        (α : Step A) (β : Step B) (f : (n : ℕ) → A n → B n)
        → (let x = Build.solution α in (n : ℕ) →
           β n (prefix (mapRun f x) n) ≡ f n (α n (prefix x n)))
        → Build.solution β ≡ mapRun f (Build.solution α)
mapFeedback α β f commutes = invEq (runPath β _) λ n →
  commutes n ∙ cong (f n) (snd (Build.center α) n)

-- A component can read the current external input, and can feed back any
-- of its earlier outputs. Closing this loop preserves external causality:
-- agreeing on the first n inputs suffices to recover the first n outputs.
module External {u v} {X : ℕ → Type u} {A : ℕ → Type v}
  (component : (n : ℕ) → History X (suc n) → History A n → A n) where

  at : Section X → Step A
  at x n = component n (prefix x (suc n))

  close : Section X → Section A
  close x = Build.solution (at x)

  private
    histories : (x y : Section X) (n : ℕ) → prefix x n ≡ prefix y n →
      Build.history (at x) n ≡ Build.history (at y) n
    histories x y zero p = refl
    histories x y (suc n) p i = past i , component n (p i) (past i)
      where past = histories x y n (cong fst p)

  causal : (x y : Section X) (n : ℕ) → prefix x n ≡ prefix y n →
    prefix (close x) n ≡ prefix (close y) n
  causal x y n p = Build.accumulated (at x) n ∙ histories x y n p ∙ sym (Build.accumulated (at y) n)

open import Cubical.Data.Nat.Properties using (discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ¬m<m; ≤-trans; ≤-sucℕ; ≤-refl)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
import Cubical.HITs.PropositionalTruncation as Trunc

module SemanticFeedback {ℓ} {A : ℕ → Type ℓ} where

  Strict : (Section A → Section A) → Type ℓ
  Strict F = (n : ℕ) (s t : Section A) → prefix s n ≡ prefix t n → F s n ≡ F t n

  -- Choose a complete run extending each finite prefix. Its untouched future
  -- only supplies an input to F; strict causality makes the chosen suffix immaterial.
  Extensions : Type ℓ
  Extensions = (n : ℕ) (h : History A n) → Σ[ s ∈ Section A ] (prefix s n ≡ h)

  private
    replace : (x : Section A) (n : ℕ) → A n → Section A
    replace x n a k with discreteℕ n k
    ... | yes p = subst A p a
    ... | no _ = x k

    replace-here : (x : Section A) (n : ℕ) (a : A n) → replace x n a n ≡ a
    replace-here x n a with discreteℕ n n
    ... | yes p = cong (λ q → subst A q a) (isSetℕ n n p refl) ∙ substRefl {B = A} a
    ... | no bad = Empty.rec (bad refl)

    replace-earlier : (x : Section A) (n : ℕ) (a : A n) (k : ℕ)
      → k < n → replace x n a k ≡ x k
    replace-earlier x n a k before with discreteℕ n k
    ... | yes p = Empty.rec (¬m<m (subst (k <_) p before))
    ... | no _ = refl

    replace-prefix : (x : Section A) (n : ℕ) (a : A n) (k : ℕ)
      → k ≤ n → prefix (replace x n a) k ≡ prefix x k
    replace-prefix x n a zero bound = refl
    replace-prefix x n a (suc k) bound i =
      replace-prefix x n a k (≤-trans ≤-sucℕ bound) i , replace-earlier x n a k bound i

  seed-extensions : Section A → Extensions
  seed-extensions seed zero h = seed , refl
  seed-extensions seed (suc n) (h , a) with seed-extensions seed n h
  ... | s , match = replace s n a , λ i →
    (replace-prefix s n a n ≤-refl ∙ match) i , replace-here s n a i

  realize : Extensions → (Section A → Section A) → Step A
  realize fill F n h = F (fst (fill n h)) n

  realize-exact : (F : Section A → Section A) → Strict F → (fill : Extensions)
    → induce (realize fill F) ≡ F
  realize-exact F delay fill i s n = delay n (fst chosen) s (snd chosen) i
    where chosen = fill n (prefix s n)

  -- Transport the whole space of equations along the path of functionals.
  -- This retains higher paths between fixed-point witnesses in the varying fibers.
  semantic-fixed : (F : Section A → Section A) → Strict F → Extensions →
    isContr (Fixed F)
  semantic-fixed F delay fill =
    subst (λ f → isContr (Fixed f))
      (realize-exact F delay fill) (fixedContract (realize fill F))

  seeded-fixed : (F : Section A → Section A) → Strict F → Section A →
    isContr (Fixed F)
  seeded-fixed F delay seed = semantic-fixed F delay (seed-extensions seed)

  -- Any candidate solution supplies its own seed. Thus the space of fixed
  -- points is always a proposition, even if no complete runs exist. Mere
  -- inhabitation of the full input suffices to recover the unique result.
  fixed-is-prop : (F : Section A → Section A) → Strict F → isProp (Fixed F)
  fixed-is-prop F delay x y = isContr→isProp (seeded-fixed F delay (fst x)) x y

  fixed-existence : (F : Section A → Section A) → Strict F → Fixed F ≃ Trunc.∥ Section A ∥₁
  fixed-existence F delay = propBiimpl→Equiv (fixed-is-prop F delay) Trunc.isPropPropTrunc
    (λ sol → Trunc.∣ fst sol ∣₁)
    (Trunc.rec (fixed-is-prop F delay) (λ seed → fst (seeded-fixed F delay seed)))

-- Strictness quantified only over complete streams is vacuous when those
-- streams are empty. At tick zero a prefix program still has to produce an offer.
module VacuousStrictness where
  EmptyStream : Type₀
  EmptyStream = Section (λ _ → Empty.⊥)

  identity-strict : (n : ℕ) (s t : EmptyStream) →
    prefix s n ≡ prefix t n → s n ≡ t n
  identity-strict n s = Empty.rec (s zero)

  no-fixed : (Σ[ s ∈ EmptyStream ] ((n : ℕ) → s n ≡ s n)) → Empty.⊥
  no-fixed sol = fst sol zero

open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import Cubical.Foundations.Path using (congPathEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtEquiv)
import ResidentProtocol as RP
import InteractionMachine as IM

-- Each press of the sole clock input advances the world. Its offer type
-- can change at every tick. No equality test on observations is involved.
module UnaryClock {ℓ} (A : ℕ → Type ℓ) where
  clock : RP.Signature ℓ ℓ ℓ
  RP.Signature.World clock = Lift ℕ
  RP.Signature.Command clock n = A (lower n)
  RP.Signature.Answer clock _ _ = Unit*
  RP.Signature.next clock n _ _ = lift (suc (lower n))

  Image : ℕ → Type ℓ
  Image n = IM.Live clock (lift n)

  after : ℕ → ℕ → ℕ
  after n zero = n
  after n (suc k) = after (suc n) k

  Tail : ℕ → Type ℓ
  Tail n = (k : ℕ) → A (after n k)

  read : {n : ℕ} → Image n → Tail n
  read m zero = IM.offer m
  read m (suc k) = read (IM.react m tt*) k

  write : {n : ℕ} → Tail n → Image n
  IM.offer (write v) = v zero
  IM.react (write {n = n} v) _ = write {n = suc n} (λ k → v (suc k))

  read-write : ∀ {n} (v : Tail n) (k : ℕ) → read (write {n = n} v) k ≡ v k
  read-write v zero = refl
  read-write {n = n} v (suc k) = read-write {n = suc n} (λ i → v (suc i)) k

  write-read : ∀ {n} (m : Image n) → write (read m) ≡ m
  IM.offer (write-read m _) = IM.offer m
  IM.react (write-read m i) tt* = write-read (IM.react m tt*) i

  at-cut : (n : ℕ) → Image n ≃ Tail n
  at-cut n = isoToEquiv (iso read (write {n = n}) (λ v → funExt (read-write {n = n} v)) write-read)

  private
    after-suc : ∀ n k → after (suc n) k ≡ suc (after n k)
    after-suc n zero = refl
    after-suc n (suc k) = after-suc (suc n) k

    from-origin : ∀ k → after zero k ≡ k
    from-origin zero = refl
    from-origin (suc k) = after-suc zero k ∙ cong suc (from-origin k)

  observations : Image zero ≃ Section A
  observations = compEquiv (at-cut zero) (pathToEquiv (λ i → (k : ℕ) → A (from-origin k i)))

  -- Re-enact a signal functional as an endomorphism of the actual live
  -- machine. Its fixed-point witness compares infinite reactive objects.
  enact : (Section A → Section A) → Image zero → Image zero
  enact F m = invEq observations (F (observations .fst m))

  fixed-images : (F : Section A → Section A)
    → (Σ[ m ∈ Image zero ] enact F m ≡ m) ≃
      Fixed F
  fixed-images F = Σ-cong-equiv observations λ m →
    compEquiv (congPathEquiv (λ _ → observations))
      (compEquiv (pathToEquiv (λ i → secEq observations (F (observations .fst m)) i ≡ observations .fst m))
                 (invEquiv funExtEquiv))

  unique-feedback : (F : Section A → Section A)
    → isContr (Fixed F)
    → isContr (Σ[ m ∈ Image zero ] enact F m ≡ m)
  unique-feedback F = isOfHLevelRespectEquiv 0 (invEquiv (fixed-images F))

  fixed-image : (α : Step A) → isContr (Σ[ m ∈ Image zero ] enact (induce α) m ≡ m)
  fixed-image α = unique-feedback (induce α) (fixedContract α)

  fixed-image-existence : (F : Section A → Section A) → SemanticFeedback.Strict F
    → (Σ[ m ∈ Image zero ] enact F m ≡ m) ≃ Trunc.∥ Section A ∥₁
  fixed-image-existence F delay = compEquiv (fixed-images F) (SemanticFeedback.fixed-existence F delay)
