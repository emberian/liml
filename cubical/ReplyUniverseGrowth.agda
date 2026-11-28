{-# OPTIONS --cubical --safe --guardedness #-}
module ReplyUniverseGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv; isProp×)
open import Cubical.Foundations.Univalence using (EquivJ)
open import Cubical.Foundations.Equiv.Fiberwise using (fibers-total)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Empty.Base using (⊥; ⊥*; rec; rec*)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
open import Cubical.Data.Sum using (_⊎_; inl; inr; Π⊎≃)
open import Cubical.Relation.Nullary using (Dec; yes; no; isProp¬; EquivPresDec)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv; Σ-cong-equiv-snd; Σ-cong-equiv-fst; Σ≡Prop; fiberProjEquiv)
open import Agda.Builtin.Nat using (_==_)
open import ReplyUniverse
open import ReplyUniverseTyping using (Formed)
import ReplyUniverseCut as Cut

type-facts : Ty → List Fact
type-facts RNat = []
type-facts (RGround r k) = support r ++ support k

field-facts : Addr → ℕ → List Fact
field-facts nat _ = []
field-facts (ground r k) v = fact r k v ∷ []

-- The selected complete receipt lists each occurrence at which it consulted
-- a fact. Repeated entries may have been justified by different proofs.
manifest : Program → Words → Words → Maybe (List Fact)
manifest (yield A t) vs [] = just (type-facts A ++ support t)
manifest (yield _ _) vs (_ ∷ _) = nothing
manifest (read _ _) vs [] = nothing
manifest (read A k) vs (v ∷ xs) =
  map-Maybe (type-facts A ++_) (map-Maybe (field-facts (address A vs) v ++_) (manifest k (v ∷ vs) xs))
manifest (branch a b p q) vs xs with eval a vs == eval b vs
... | true = map-Maybe (support a ++_) (map-Maybe (support b ++_) (manifest p vs xs))
... | false = map-Maybe (support a ++_) (map-Maybe (support b ++_) (manifest q vs xs))

private
  both : ∀ {a b c d} {A : Type a} {B : Type b} {C : Type c} {D : Type d} →
    A ≃ C → B ≃ D → (A × B) ≃ (C × D)
  both f g = Σ-cong-equiv f (λ _ → g)

module At {e} (J : ℕ → ℕ → ℕ → Type e) where
  module F = Cut.At J

  Evidence : Fact → Type e
  Evidence (fact r k v) = J r k v

  All : List Fact → Type e
  All [] = Unit*
  All (f ∷ fs) = Evidence f × All fs

  Can : Maybe (List Fact) → Type e
  Can nothing = ⊥*
  Can (just fs) = All fs

  append-all : ∀ xs ys → (All xs × All ys) ≃ All (xs ++ ys)
  append-all [] ys = isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl))
  append-all (x ∷ xs) ys = isoToEquiv (iso (λ z → fst (fst z) , snd (fst z) , snd z)
    (λ z → (fst z , fst (snd z)) , snd (snd z)) (λ _ → refl) (λ _ → refl))
    ∙ₑ both (idEquiv _) (append-all xs ys)

  prepend : ∀ xs m → (All xs × Can m) ≃ Can (map-Maybe (xs ++_) m)
  prepend xs (just ys) = append-all xs ys
  prepend xs nothing = isoToEquiv (iso snd rec* (λ z → rec* z) (λ z → rec* (snd z)))

  terms : ∀ t → F.C.Supported t ≃ All (support t)
  terms (var _) = idEquiv _
  terms (lit _) = idEquiv _
  terms (known r k v) = isoToEquiv (iso (_, tt*) fst (λ _ → refl) (λ _ → refl))
  terms (add a b) = both (terms a) (terms b) ∙ₑ append-all (support a) (support b)
  terms (bind a b) = both (terms a) (terms b) ∙ₑ append-all (support a) (support b)
  terms (seal r k v) = both (terms r) (both (terms k) (terms v) ∙ₑ append-all (support k) (support v))
    ∙ₑ append-all (support r) (support k ++ support v)

  types : ∀ A → F.C.SupportedTy A ≃ All (type-facts A)
  types RNat = idEquiv _
  types (RGround r k) = both (terms r) (terms k) ∙ₑ append-all (support r) (support k)

  items : ∀ a v → F.C.Evidence a v ≃ All (field-facts a v)
  items nat _ = idEquiv _
  items (ground r k) v = terms (known r k v)

  private
    cons₂ : ∀ {A B C : Type e} xs ys m → A ≃ All xs → B ≃ All ys → C ≃ Can m →
      (A × B × C) ≃ Can (map-Maybe (xs ++_) (map-Maybe (ys ++_) m))
    cons₂ xs ys m f g h = both f (both g h ∙ₑ prepend ys m) ∙ₑ prepend xs (map-Maybe (ys ++_) m)

  exact : ∀ p vs xs → F.Complete p vs xs ≃ Can (manifest p vs xs)
  exact (yield A t) vs [] = both (types A) (terms t) ∙ₑ append-all (type-facts A) (support t)
  exact (yield _ _) vs (_ ∷ _) = idEquiv _
  exact (read _ _) vs [] = idEquiv _
  exact (read A k) vs (v ∷ xs) =
    cons₂ (type-facts A) (field-facts (address A vs) v) (manifest k (v ∷ vs) xs)
      (types A) (items (address A vs) v) (exact k (v ∷ vs) xs)
  exact (branch a b p q) vs xs with eval a vs == eval b vs
  ... | true = cons₂ (support a) (support b) (manifest p vs xs) (terms a) (terms b) (exact p vs xs)
  ... | false = cons₂ (support a) (support b) (manifest q vs xs) (terms a) (terms b) (exact q vs xs)

  Record : Program → Words → Type e
  Record p vs = Σ Words (λ xs → Can (manifest p vs xs))

  receipts : ∀ {Γ p} (d : Formed Γ p) vs E → F.M.P.Play (F.M.run d vs E) ≃ Record p vs
  receipts {p = p} d vs E = F.M.complete (F.M.run d vs E)
    ∙ₑ Σ-cong-equiv-snd (λ xs → F.at-prefix d vs E xs ∙ₑ exact p vs xs)

-- A change in the proof space of any one manifest entry can matter. The
-- comparison is relative to a specified inclusion or map on every fact.
module Along {e f} {J : ℕ → ℕ → ℕ → Type e} {K : ℕ → ℕ → ℕ → Type f}
  (grow : ∀ r k v → J r k v → K r k v) where
  module Old = At J
  module New = At K

  fact-map : ∀ g → Old.Evidence g → New.Evidence g
  fact-map (fact r k v) = grow r k v

  map-all : ∀ fs → Old.All fs → New.All fs
  map-all [] _ = tt*
  map-all (g ∷ fs) (h , hs) = fact-map g h , map-all fs hs

  map-can : ∀ m → Old.Can m → New.Can m
  map-can nothing = rec*
  map-can (just fs) = map-all fs

  change : ∀ p vs → Old.Record p vs → New.Record p vs
  change p vs (xs , hs) = xs , map-can (manifest p vs xs) hs

  Local : ∀ fs → New.All fs → Type (ℓ-max e f)
  Local [] _ = Unit*
  Local (g ∷ fs) (h , hs) = fiber (fact-map g) h × Local fs hs

  pieces : ∀ fs (hs : New.All fs) → fiber (map-all fs) hs ≃ Local fs hs
  pieces [] hs = isoToEquiv (iso (λ _ → tt*) (λ _ → tt* , refl) (λ _ → refl) (λ _ → refl))
  pieces (g ∷ fs) (h , hs) =
    isoToEquiv (iso
      (λ z → (fst (fst z) , cong fst (snd z)) , (snd (fst z) , cong snd (snd z)))
      (λ z → (fst (fst z) , fst (snd z)) , λ i → snd (fst z) i , snd (snd z) i)
      (λ _ → refl) (λ _ → refl))
    ∙ₑ both (idEquiv _) (pieces fs hs)

  Origins : ∀ m → New.Can m → Type (ℓ-max e f)
  Origins nothing = rec*
  Origins (just fs) = Local fs

  origin : ∀ m (h : New.Can m) → fiber (map-can m) h ≃ Origins m h
  origin nothing h = rec* h
  origin (just fs) h = pieces fs h

  -- This includes the equality to the *particular* receiving record.
  -- Multiple witnesses for one earlier fact give multiple possible origins.
  record-origins : ∀ p vs (y : New.Record p vs) →
    fiber (change p vs) y ≃ Origins (manifest p vs (fst y)) (snd y)
  record-origins p vs (xs , hs) = isoToEquiv
    (fibers-total (λ ws → Old.Can (manifest p vs ws)) (λ ws → New.Can (manifest p vs ws))
      (λ ws → map-can (manifest p vs ws))) ∙ₑ origin (manifest p vs xs) hs

  module Executions {Γ p} (d : Formed Γ p) (vs : Words)
    (old : Old.F.C.Env Γ (registers vs)) (new : New.F.C.Env Γ (registers vs)) where
    old-run = Old.F.M.run d vs old
    new-run = New.F.M.run d vs new
    private
      old-code = Old.receipts d vs old
      new-code = New.receipts d vs new

    promote : Old.F.M.P.Play old-run → New.F.M.P.Play new-run
    promote α = invEq new-code (change p vs (equivFun old-code α))

    keep-words : ∀ α → New.F.M.fields new-run (promote α) ≡ Old.F.M.fields old-run α
    keep-words α = cong fst (secEq new-code (change p vs (equivFun old-code α)))

    -- Equality is to the specified whole receiving execution. In particular
    -- it constrains the provenance of every repeated ground assessment.
    exact-origins : (β : New.F.M.P.Play new-run) →
      let y = equivFun new-code β in fiber promote β ≃ Origins (manifest p vs (fst y)) (snd y)
    exact-origins β =
      Σ-cong-equiv-snd (λ α → congEquiv new-code ∙ₑ
        compPathlEquiv (sym (secEq new-code (change p vs (equivFun old-code α)))))
      ∙ₑ Σ-cong-equiv-fst {B = λ x → change p vs x ≡ equivFun new-code β} old-code
      ∙ₑ record-origins p vs (equivFun new-code β)

  module Detect (one : ∀ g (h : New.Evidence g) → isProp (fiber (fact-map g) h))
                (find : ∀ g (h : New.Evidence g) → Dec (fiber (fact-map g) h)) where
    private
      unique : ∀ fs hs → isProp (Local fs hs)
      unique [] _ = isPropUnit*
      unique (g ∷ fs) (h , hs) = isProp× (one g h) (unique fs hs)

      lookup : ∀ fs hs → Dec (Local fs hs)
      lookup [] _ = yes tt*
      lookup (g ∷ fs) (h , hs) with find g h
      ... | no missing = no λ origins → missing (fst origins)
      ... | yes old with lookup fs hs
      ...   | no missing = no λ origins → missing (snd origins)
      ...   | yes more = yes (old , more)

    single : ∀ m h → isProp (Origins m h)
    single nothing h = rec* h
    single (just fs) hs = unique fs hs

    decide : ∀ m h → Dec (Origins m h)
    decide nothing h = rec* h
    decide (just fs) hs = lookup fs hs

-- Decidable embeddings of the ground evidence give a decidable, unique
-- historical origin for each replay that has one. A predicate itself may
-- have arbitrarily high proof types. Fixing its old proof leaves precisely
-- one obligation on each new *complete execution* with no historical lift.
module Sections {e} {J K : ℕ → ℕ → ℕ → Type e} (grow : ∀ r k v → J r k v → K r k v) where
  module A = Along grow
  module For (one : ∀ g h → isProp (fiber (A.fact-map g) h)) (find : ∀ g h → Dec (fiber (A.fact-map g) h))
    {Γ p} (d : Formed Γ p) vs E₀ E₁ where
    module D = A.Detect one find
    module X = A.Executions d vs E₀ E₁
    Old = A.Old.F.M.P.Play X.old-run
    New = A.New.F.M.P.Play X.new-run
    promote = X.promote

    private
      code = A.New.receipts d vs E₁
    abstract
      dec : ∀ y → Dec (fiber promote y)
      dec y = EquivPresDec (invEquiv (X.exact-origins y)) (D.decide (manifest p vs (fst (equivFun code y))) (snd (equivFun code y)))
      prop : ∀ y → isProp (fiber promote y)
      prop y = isOfHLevelRespectEquiv 1 (invEquiv (X.exact-origins y)) (D.single (manifest p vs (fst (equivFun code y))) (snd (equivFun code y)))

    Fresh = Σ[ y ∈ New ] (fiber promote y → ⊥)

    join : Old ⊎ Fresh → New
    join (inl x) = promote x
    join (inr fresh) = fst fresh

    private
      classify : New → Old ⊎ Fresh
      classify y with dec y
      ... | yes (x , _) = inl x
      ... | no missing = inr (y , missing)

      right : ∀ y → join (classify y) ≡ y
      right y with dec y
      ... | yes (x , h) = h
      ... | no missing = refl

      left : ∀ x → classify (join x) ≡ x
      left (inl x) with dec (promote x)
      ... | yes prev = cong inl (cong fst (prop (promote x) prev (x , refl)))
      ... | no missing = rec (missing (x , refl))
      left (inr (y , absent)) with dec y
      ... | yes prev = rec (absent prev)
      ... | no missing = cong inr (Σ≡Prop (λ v → isProp¬ (fiber promote v)) refl)

    partition : Old ⊎ Fresh ≃ New
    partition = isoToEquiv (iso join classify right left)

    module Predicate {w} (P : New → Type w) where
      private
        by-domain : ∀ {Z : Type e} (h : Z ≃ New) →
          ((y : New) → P y) ≃ ((z : Z) → P (fst h z))
        by-domain h = (λ f z → f (fst h z)) ,
          EquivJ (λ Z h → isEquiv (λ (f : (y : New) → P y) (z : Z) → f (fst h z)))
            (snd (idEquiv _)) h

      box : ((y : New) → P y) ≃ (((x : Old) → P (promote x)) × ((f : Fresh) → P (fst f)))
      box = by-domain partition ∙ₑ Π⊎≃

      restrict : ((y : New) → P y) → ((x : Old) → P (promote x))
      restrict h x = h (promote x)

      extensions : (saved : (x : Old) → P (promote x)) →
        fiber restrict saved ≃ ((f : Fresh) → P (fst f))
      extensions saved = Σ-cong-equiv-fst {B = λ t → fst t ≡ saved} box
        ∙ₑ invEquiv (fiberProjEquiv _ (λ _ → (f : Fresh) → P (fst f)) saved)
