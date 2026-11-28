{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseEvidence where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Functions.Embedding using (isEmbedding; hasPropFibers→isEmbedding; isEmbedding→hasPropFibers)
open import Cubical.Data.Sigma.Properties using (fiberProjEquiv)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁; squash₁)
open import ReplyUniverse
import ReplyUniverseTyping as T

module At {e : Level} (J : ℕ → ℕ → ℕ → Type e) where
  open T.Cut J public using (Evidence; Entry)

  word : ∀ {a} → Entry a → ℕ
  word = fst

  -- An address and a word determine exactly this fiber of *possible*
  -- evidence for it, including its paths and paths between paths.
  lost : (a : Addr) (n : ℕ) → Evidence a n ≃ fiber (word {a}) n
  lost a = fiberProjEquiv ℕ (Evidence a)

  faithful : (a : Addr) → (∀ n → isProp (Evidence a n)) → isEmbedding (word {a})
  faithful a unique = hasPropFibers→isEmbedding λ n → isOfHLevelRespectEquiv 1 (lost a n) (unique n)

  necessary : (a : Addr) → isEmbedding (word {a}) → ∀ n → isProp (Evidence a n)
  necessary a emb n = isOfHLevelRespectEquiv 1 (invEquiv (lost a n)) (isEmbedding→hasPropFibers emb n)

  Admitted : Addr → Type e
  Admitted a = Σ ℕ (λ n → ∥ Evidence a n ∥₁)

  admit : ∀ {a} → Entry a → Admitted a
  admit (n , reason) = n , ∣ reason ∣₁

  same-admission : ∀ {a n} (h k : Evidence a n) → admit {a} (n , h) ≡ admit {a} (n , k)
  same-admission {n = n} h k i = n , squash₁ ∣ h ∣₁ ∣ k ∣₁ i

  -- A semantic source family can use this wire address when a chart
  -- identifies all its inhabitants and their paths with these entries.
  record Chart {u : Level} (U : Type u) (a : Addr) : Type (ℓ-max u e) where
    constructor chart
    field points : U ≃ Entry a

    write : U → ℕ
    write x = fst (equivFun points x)

    read-at : (n : ℕ) → Evidence a n → U
    read-at n h = invEq points (n , h)

    read-written : (x : U) → read-at (write x) (snd (equivFun points x)) ≡ x
    read-written = retEq points

  intrinsic : (a : Addr) → Chart (Entry a) a
  intrinsic a = chart (idEquiv (Entry a))

  module Table (decide : ∀ r k v → Dec (J r k v)) where
    check : ∀ a n → Dec (Evidence a n)
    check nat n = yes tt*
    check (ground r k) n = decide r k n

    decode : (a : Addr) → ℕ → Maybe (Entry a)
    decode a n with check a n
    ... | no _ = nothing
    ... | yes reason = just (n , reason)

    round-word : ∀ {a} (x : Entry a) → map-Maybe (word {a}) (decode a (word {a} x)) ≡ just (word {a} x)
    round-word {a} (n , h) with check a n
    ... | no ¬h = Cubical.Data.Empty.Base.rec (¬h h)
    ... | yes _ = refl

    round-admission : ∀ {a} (x : Entry a) → map-Maybe (admit {a}) (decode a (word {a} x)) ≡ just (admit {a} x)
    round-admission {a} (n , h) with check a n
    ... | no ¬h = Cubical.Data.Empty.Base.rec (¬h h)
    ... | yes k = cong just (same-admission {a} k h)

    round-entry : ∀ {a} → (∀ n → isProp (Evidence a n)) →
      (x : Entry a) → decode a (word {a} x) ≡ just x
    round-entry {a} unique (n , h) with check a n
    ... | no ¬h = Cubical.Data.Empty.Base.rec (¬h h)
    ... | yes k = cong just (λ i → n , unique n k h i)

-- A word action must say how evidence above *that* word changes. This
-- input allows arbitrary proof types, so the action also moves their paths.
module Change {e f} {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f}
              (a b : Addr) where
  private module L = At J
  private module R = At K

  record Action : Type (ℓ-max e f) where
    field
      on-word : ℕ → ℕ
      on-evidence : ∀ n → L.Evidence a n → R.Evidence b (on-word n)

    carry : L.Entry a → R.Entry b
    carry (n , h) = on-word n , on-evidence n h

    erase-carry : ∀ v → R.word {b} (carry v) ≡ on-word (L.word {a} v)
    erase-carry v = refl

    carry-line : ∀ {u v : L.Entry a} (p : u ≡ v) → carry u ≡ carry v
    carry-line = cong carry

compose : ∀ {e f g} {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f} {M : ℕ → ℕ → ℕ → Type g}
  {a b c} → Change.Action {J = J} {K} a b → Change.Action {J = K} {M} b c → Change.Action {J = J} {M} a c
compose l r = record
  { on-word = λ n → A.on-word r (A.on-word l n)
  ; on-evidence = λ n h → A.on-evidence r (A.on-word l n) (A.on-evidence l n h) }
  where module A = Change.Action

-- A resident at a different chart can decode the transported evidence
-- against the receiving representation. The intermediate chart cancels
-- using its actual section homotopy, including any higher evidence.
module Charts {u v z e f g}
  {U : Type u} {V : Type v} {Z : Type z}
  {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f} {M : ℕ → ℕ → ℕ → Type g}
  {a b c : Addr} (source : At.Chart J U a) (middle : At.Chart K V b) (dest : At.Chart M Z c)
  (left : Change.Action {J = J} {K} a b) (right : Change.Action {J = K} {M} b c) where
  private
    module A = Change.Action
    module L = At.Chart source
    module B = At.Chart middle
    module R = At.Chart dest

  first : U → V
  first x = invEq B.points (A.carry left (equivFun L.points x))
  second : V → Z
  second x = invEq R.points (A.carry right (equivFun B.points x))

  readback : ∀ x → B.write (first x) ≡ A.on-word left (L.write x)
  readback x = cong fst (secEq B.points (A.carry left (equivFun L.points x)))

  composed : (x : U) → second (first x) ≡ invEq R.points (A.carry (compose left right) (equivFun L.points x))
  composed x = cong (λ v → invEq R.points (A.carry right v)) (secEq B.points (A.carry left (equivFun L.points x)))

-- Both reasons inhabit the same ground fact and survive as different
-- entries. A decoder reading that word alone cannot promise both back.
module Collision where
  J = λ (_ _ _ : ℕ) → Bool
  module L = At J
  a = ground 13 50
  left right : L.Entry a
  left = 88 , true
  right = 88 , false
  same-word : L.word {a} left ≡ L.word {a} right
  same-word = refl
  distinct : left ≡ right → ⊥
  distinct p = true≢false (cong snd p)
  no-retraction : (restore : ℕ → L.Entry a) → (∀ x → restore (L.word {a} x) ≡ x) → ⊥
  no-retraction restore law = distinct (sym (law left) ∙ law right)
