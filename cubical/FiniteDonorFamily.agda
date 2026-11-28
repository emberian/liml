{-# OPTIONS --cubical --safe --guardedness #-}
module FiniteDonorFamily where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
import FiniteDonors

-- A consumer receives the answers as distinct, typed arguments in slot order.
Curried : ∀ {ℓ} (n : ℕ) → (Fin n → Type ℓ) → Type ℓ → Type ℓ
Curried zero D R = R
Curried (suc n) D R = D fzero → Curried n (λ i → D (fsuc i)) R

applyFamily : ∀ {ℓ} (n : ℕ) {D : Fin n → Type ℓ} {R : Type ℓ} →
              Curried n D R → ((i : Fin n) → D i) → R
applyFamily zero c v = c
applyFamily (suc n) c v = applyFamily n (c (v fzero)) (λ i → v (fsuc i))

-- Match on a slot of arbitrary dimension. Keeping its dimension general makes
-- the eliminator compute on transports in Cubical Agda as well.
private
  HeadTail : ∀ {ℓ} (n : ℕ) → (Fin n → Type ℓ) → Type ℓ
  HeadTail zero D = Unit*
  HeadTail (suc n) D = Σ[ _ ∈ D fzero ] ((i : Fin n) → D (fsuc i))

  lookupRow : ∀ {ℓ n} (i : Fin n) (D : Fin n → Type ℓ) → HeadTail n D → D i
  lookupRow fzero D rows = fst rows
  lookupRow (fsuc i) D rows = snd rows i

-- Install a consumer defined on a completed section. Currying carries no
-- donor values: every argument remains open until its own demand is answered.
curryFamily : ∀ {ℓ} (n : ℕ) {D : Fin n → Type ℓ} {R : Type ℓ} →
              (((i : Fin n) → D i) → R) → Curried n D R
curryFamily zero h = h (λ ())
curryFamily (suc n) {D} h a =
  curryFamily n (λ tail → h (λ i → lookupRow i D (a , tail)))

curry-apply : ∀ {ℓ} (n : ℕ) {D : Fin n → Type ℓ} {R : Type ℓ}
  (h : ((i : Fin n) → D i) → R) (f : (i : Fin n) → D i) →
  applyFamily n (curryFamily n h) f ≡ h f
curry-apply zero h f = cong h (funExt (λ ()))
curry-apply (suc n) {D} h f =
  curry-apply n (λ tail → h (λ i → lookupRow i D (f fzero , tail))) (λ i → f (fsuc i))
  ∙ cong h (funExt (λ i → lookupRow i (λ j → lookupRow j D (f fzero , (λ k → f (fsuc k))) ≡ f j)
                                  (refl , λ _ → refl)))

slots : (n : ℕ) → List (Fin n)
slots zero = []
slots (suc n) = fzero ∷ map fsuc (slots n)

module Collect {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module D = FiniteDonors.Collect X F gate
  module M = D.M
  open M

  -- A batch is open source. Each key can depend on the initial environment.
  -- Holding the cut fixed across the batch lets every warrant live in the
  -- initial context. The caller supplies syntax for the consumer as well.
  record Batch (n : ℕ) {G : Type ℓ} (Γ : Con G) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    field
      current : G → X
      currentTerm : Tm G (λ _ → X) current
      key : Fin n → G → X
      keyTerm : (i : Fin n) → Tm G (λ _ → X) (key i)
      warrant : (i : Fin n) (g : G) → F (gate (current g) (key i g))
      warrantTerm : (i : Fin n) → Tm G (λ g → F (gate (current g) (key i g))) (warrant i)
      consumer : (g : G) → Curried n (λ i → F (key i g)) (A (current g))
      consumerTerm : Tm G (λ g → Curried n (λ i → F (key i g)) (A (current g))) consumer
  open Batch

  -- Under the reply binder the consumer applies to the just-received answer.
  -- The rest of the queries keep referring to their original lexical scope.
  afterFirst : ∀ {n G} {Γ : Con G} {A} (b : Batch (suc n) Γ A) →
               Batch n (extend Γ (evidence (keyTerm b fzero))) A
  current (afterFirst b) z = current b (fst z)
  currentTerm (afterFirst b) = inst (currentTerm b) wk
  key (afterFirst b) i z = key b (fsuc i) (fst z)
  keyTerm (afterFirst b) i = inst (keyTerm b (fsuc i)) wk
  warrant (afterFirst b) i z = warrant b (fsuc i) (fst z)
  warrantTerm (afterFirst b) i = inst (warrantTerm b (fsuc i)) wk
  consumer (afterFirst b) (g , v) = consumer b g v
  consumerTerm (afterFirst {n} {A = A} b) =
    app {B = λ z → Curried n (λ i → F (key b (fsuc i) (fst (fst z))))
                             (A (current b (fst (fst z))))}
        (inst (consumerTerm b) wk) top

  rows : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) → D.Layout Γ (current b) A n
  rows {zero} b = D.done (consumerTerm b)
  rows {suc n} b =
    D.missing (keyTerm b fzero) (warrantTerm b fzero) (inst (currentTerm b) wk)
              (rows (afterFirst b))

  collect : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) → Body Γ (current b) A
  collect b = D.compile (rows b) ident

  familyImage : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) →
                Ty One (λ z → A (snd z)) → Image Γ A
  familyImage b a = D.image (currentTerm b) a (rows b)

  Answers : ∀ {n G} {Γ : Con G} {A} → Batch n Γ A → G → Type ℓ
  Answers {n} b g = (i : Fin n) → F (key b i g)

  tabulate : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
           Answers b g → D.Answers (rows b) g
  tabulate {zero} b g f = tt*
  tabulate {suc n} b g f =
    f fzero , tabulate (afterFirst b) (g , f fzero) (λ i → f (fsuc i))

  index : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
            D.Answers (rows b) g → Answers b g
  index {zero} b g r ()
  index {suc n} b g (v , r) i =
    lookupRow i (λ j → F (key b j g)) (v , index (afterFirst b) (g , v) r)

  tabulate-index : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
    (r : D.Answers (rows b) g) → tabulate b g (index b g r) ≡ r
  tabulate-index {zero} b g tt* = refl
  tabulate-index {suc n} b g (v , r) t =
    v , tabulate-index (afterFirst b) (g , v) r t

  index-tabulate-at : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
    (f : Answers b g) (i : Fin n) → index b g (tabulate b g f) i ≡ f i
  index-tabulate-at {zero} b g f ()
  index-tabulate-at {suc n} b g f i =
    lookupRow i (λ j → index b g (tabulate b g f) j ≡ f j)
      (refl , index-tabulate-at (afterFirst b) (g , f fzero) (λ j → f (fsuc j)))

  table-family : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
                 D.Answers (rows b) g ≃ Answers b g
  table-family b g = isoToEquiv
    (iso (index b g) (tabulate b g) (λ f → funExt (index-tabulate-at b g f))
         (tabulate-index b g))

  supply : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
           Answers b g → Run (collect b) g
  supply {Γ = Γ} b g f = D.feed Γ (rows b) ident g (tabulate b g f)

  recover : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
            Run (collect b) g → Answers b g
  recover {Γ = Γ} b g r = index b g (D.extract Γ (rows b) ident g r)

  complete-family : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
                    Run (collect b) g ≃ Answers b g
  complete-family {Γ = Γ} b g =
    isoToEquiv (iso (D.extract Γ (rows b) ident g) (D.feed Γ (rows b) ident g)
         (D.extract-feed Γ (rows b) ident g) (D.feed-extract Γ (rows b) ident g))
      ∙ₑ table-family b g

  complete-play : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) →
                  P.Play (denote (collect b) g) ≃ Answers b g
  complete-play {Γ = Γ} b g = D.classify Γ (rows b) ident g ∙ₑ table-family b g

  consume-table : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
    (a : D.Answers (rows b) g) →
    D.outcome (rows b) g a ≡ (current b g , applyFamily n (consumer b g) (index b g a))
  consume-table {zero} b g a = refl
  consume-table {suc n} b g (v , a) = consume-table (afterFirst b) (g , v) a

  return-law : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) (r : Run (collect b) g) →
    (stop (collect b) g r , result (collect b) g r) ≡
    (current b g , applyFamily n (consumer b g) (recover b g r))
  return-law {Γ = Γ} b g r =
    D.result-law Γ (rows b) ident g r ∙ consume-table b g (D.extract Γ (rows b) ident g r)

  stays : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
    (r : Run (collect b) g) → stop (collect b) g r ≡ current b g
  stays b g r i = fst (return-law b g r i)

  consumed : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) (r : Run (collect b) g) →
    PathP (λ t → A (stays b g r t)) (result (collect b) g r)
          (applyFamily n (consumer b g) (recover b g r))
  consumed b g r i = snd (return-law b g r i)

  private
    requested-all : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
      (a : D.Answers (rows b) g) → D.requested (rows b) g a ≡ slots n
    requested-all {zero} b g a = refl
    requested-all {suc n} b g (v , a) i =
      fzero ∷ map fsuc (requested-all (afterFirst b) (g , v) a i)

    lookup-index : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G)
      (a : D.Answers (rows b) g) (i : Fin n) →
      D.lookup (rows b) g a i ≡ (key b i g , index b g a i)
    lookup-index {zero} b g a ()
    lookup-index {suc n} b g a@(v , rest) i =
      lookupRow i (λ j → D.lookup (rows b) g a j ≡ (key b j g , index b g a j))
                (refl , lookup-index (afterFirst b) (g , v) rest)

  batch-log : ∀ {n G} {Γ : Con G} {A} (b : Batch n Γ A) (g : G) (r : Run (collect b) g) →
    D.log (collect b) g r ≡ map (λ i → key b i g , recover b g r i) (slots n)
  batch-log {Γ = Γ} b g r =
    D.trace-law Γ (rows b) ident g r ∙
    (λ t → map (λ i → lookup-index b g a i t) (requested-all b g a t))
    where a = D.extract Γ (rows b) ident g r
