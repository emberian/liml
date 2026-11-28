{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteIteration where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; _∙ₑ_; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Empty.Base as E using (⊥*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd; ≃-×)
open import Cubical.Data.Unit.Base using (Unit; tt)
import ReflectedRelationBase as Base
import EffectFiniteBlock

-- Only a measurement at a specifically declared and warranted port
-- introduces a count. Lexical slots hold actual observations of a run.
data Count : ℕ → Type₀ where
  literal : ∀ {n} → ℕ → Count n
  last : ∀ {n} → Count (suc n)
  old : ∀ {n} → Count n → Count (suc n)
  plus : ∀ {n} → Count n → Count n → Count n

Counts : ℕ → Type₀
Counts zero = Unit
Counts (suc n) = Counts n × ℕ

blank : Counts zero
blank = tt

count : ∀ {n} → Count n → Counts n → ℕ
count (literal k) _ = k
count last ns = snd ns
count (old e) ns = count e (fst ns)
count (plus e f) ns = count e ns + count f ns

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
              (Port : Type ℓ) (name : Port → Atom) where
  module O = Base.Over Atom Edge
  module S = O.S

  -- A decoder follows the *occurrence* of its port through an explicit
  -- contextual substitution, even when that changes its syntactic key.
  data Site (s : Port) : (Γ : S.Con) → S.Key Γ → Type ℓ where
    named : ∀ {Γ} → Site s Γ (S.atom (name s))
    reindex : ∀ {Γ Δ q} → Site s Γ q → (σ : S.Sub Δ Γ) → Site s Δ (S.at q σ)

  -- Blocks resume at their entrant's cut after each iteration. Inner
  -- measurements keep the raw reply available in the ordinary telescope
  -- and the decoded count in the numerical telescope.
  data Block : (Γ : S.Con) → S.Key Γ → ℕ → Type ℓ where
    skip : ∀ {Γ x n} → Block Γ x n
    emit : ∀ {Γ x n} (q : S.Key Γ) → S.Tm Γ (S.reply (S.gate x q)) → Block Γ x n
    block-seq : ∀ {Γ x n} → Block Γ x n → Block Γ x n → Block Γ x n
    repeat : ∀ {Γ x n} → Count n → Block Γ x n → Block Γ x n
    inspect : ∀ {Γ x n q} (s : Port) → Site s Γ q → S.Tm Γ (S.reply (S.gate x q)) →
              Block (Γ S.▻ S.reply q) (S.at x S.drop) (suc n) → Block Γ x n
    repeat-zero : ∀ {Γ x n} (b : Block Γ x n) → repeat (literal 0) b ≡ skip
    repeat-suc : ∀ {Γ x n} (k : ℕ) (b : Block Γ x n)
               → repeat (literal (suc k)) b ≡ block-seq b (repeat (literal k) b)

  data Code : (Γ : S.Con) → S.Key Γ → S.Ty (S.names Γ) → ℕ → Type ℓ where
    embedded : ∀ {Γ x a n} → S.Cmd Γ x a → Code Γ x a n
    before : ∀ {Γ x a n} → Block Γ x n → Code Γ x a n → Code Γ x a n
    measure : ∀ {Γ x a n q} (s : Port) → Site s Γ q → S.Tm Γ (S.reply (S.gate x q)) →
              (route : S.Key (Γ S.▻ S.reply q)) →
              Code (Γ S.▻ S.reply q) route (S.pull a (S.lift-name S.drop)) (suc n) → Code Γ x a n

  module Interpret {m} (K : O.Ground m)
         (decode : (s : Port) → O.Ground.Ticket K (O.Ground.point K (name s)) → ℕ) where
    module M = O.Sem K
    module C = EffectFiniteBlock.For (O.Ground.World K) (O.Ground.Ticket K) (O.Ground.policy K)

    reading : ∀ {Γ q} (s : Port) → Site s Γ q → (γ : M.Env Γ)
            → O.Ground.Ticket K (M.val-key q γ) → ℕ
    reading s named γ = decode s
    reading s (reindex k σ) γ = reading s k (M.env σ γ)

    block : ∀ {Γ x n} → Block Γ x n → (γ : M.Env Γ) → Counts n → C.Activity (M.val-key x γ)
    block skip γ ns = C.done
    block (emit q w) γ ns = C.send (M.val-key q γ) (M.val w γ) (λ _ → C.done)
    block (block-seq l r) γ ns = C.compose (block l γ ns) (block r γ ns)
    block (repeat e b) γ ns = C.times (count e ns) (block b γ ns)
    block (inspect s k w b) γ ns = C.send _ (M.val w γ)
      (λ v → block b (γ , v) (ns , reading s k γ v))
    block (repeat-zero b i) γ ns = C.done
    block (repeat-suc k b i) γ ns = C.compose (block b γ ns) (C.times k (block b γ ns))

    execute : ∀ {Γ x a n} → Code Γ x a n → (γ : M.Env Γ) → Counts n →
              M.P.Program (λ w → M.El a (γ , w)) (M.val-key x γ)
    execute (embedded c) γ ns = M.execute c γ
    execute (before b k) γ ns = C.lower (block b γ ns) (execute k γ ns)
    execute (measure s site w route k) γ ns = M.P.call
      (_ , M.val w γ , λ v → M.val-key route (γ , v))
      (λ v → execute k (γ , v) (ns , reading s site γ v))

    -- Complete source receipts expose all block histories, then the
    -- continuation receipt at the cut chosen by the actual raw answer.
    Run : ∀ {Γ x a n} → Code Γ x a n → M.Env Γ → Counts n → Type m
    Run (embedded c) γ ns = M.P.Play (M.execute c γ)
    Run (before b k) γ ns = C.Story (block b γ ns) × Run k γ ns
    Run (measure {q = q} s site w route k) γ ns =
      Σ[ v ∈ O.Ground.Ticket K (M.val-key q γ) ] Run k (γ , v) (ns , reading s site γ v)

    adequacy : ∀ {Γ x a n} (t : Code Γ x a n) (γ : M.Env Γ) (ns : Counts n) →
               Run t γ ns ≃ M.P.Play (execute t γ ns)
    adequacy (embedded c) γ ns = idEquiv _
    adequacy (before b k) γ ns =
         ≃-× (idEquiv _) (adequacy k γ ns)
      ∙ₑ C.run-equiv (block b γ ns) (execute k γ ns)
    adequacy (measure s site w route k) γ ns =
      Σ-cong-equiv-snd (λ v → adequacy k (γ , v) (ns , reading s site γ v))

    grade : ∀ {Γ x a n} (t : Code Γ x a n) (γ : M.Env Γ) (ns : Counts n) → Run t γ ns → ℕ
    grade (embedded c) γ ns = C.count (M.execute c γ)
    grade (before b k) γ ns (s , r) = C.cost (block b γ ns) s + grade k γ ns r
    grade (measure s site w route k) γ ns (v , r) = suc (grade k (γ , v) (ns , reading s site γ v) r)

    grade-sound : ∀ {Γ x a n} (t : Code Γ x a n) (γ : M.Env Γ) (ns : Counts n) (r : Run t γ ns) →
      C.count (execute t γ ns) (adequacy t γ ns .fst r) ≡ grade t γ ns r
    grade-sound (embedded c) γ ns r = refl
    grade-sound (before b k) γ ns (s , r) =
      C.grade-add (block b γ ns) (execute k γ ns) s (adequacy k γ ns .fst r) ∙
      cong (C.cost (block b γ ns) s +_) (grade-sound k γ ns r)
    grade-sound (measure s site w route k) γ ns (v , r) =
      cong suc (grade-sound k (γ , v) (ns , reading s site γ v) r)

    outcome : ∀ {Γ x a n} (t : Code Γ x a n) (γ : M.Env Γ) (ns : Counts n) →
      Run t γ ns → Σ[ end ∈ O.Ground.World K ] M.El a (γ , end)
    outcome (embedded c) γ ns r = M.P.end (M.execute c γ) r , M.P.value (M.execute c γ) r
    outcome (before b k) γ ns (_ , r) = outcome k γ ns r
    outcome (measure s site w route k) γ ns (v , r) = outcome k (γ , v) (ns , reading s site γ v) r

    outcome-sound : ∀ {Γ x a n} (t : Code Γ x a n) (γ : M.Env Γ) (ns : Counts n) (r : Run t γ ns) →
      (M.P.end (execute t γ ns) (adequacy t γ ns .fst r) ,
       M.P.value (execute t γ ns) (adequacy t γ ns .fst r)) ≡ outcome t γ ns r
    outcome-sound (embedded c) γ ns r = refl
    outcome-sound (before b k) γ ns (s , r) =
      C.outcome (block b γ ns) (execute k γ ns) s (adequacy k γ ns .fst r) ∙ outcome-sound k γ ns r
    outcome-sound (measure s site w route k) γ ns (v , r) =
      outcome-sound k (γ , v) (ns , reading s site γ v) r

  -- The embedding of old commands reflects the full path space of the
  -- quotient language. The new forms cannot identify two old proofs.
  module Conservative {Γ x a} (n : ℕ) (c : S.Cmd Γ x a) where
    base : S.Cmd Γ x a → Code Γ x a n
    base = embedded

    Origin : Code Γ x a n → Type ℓ
    Origin (embedded d) = c ≡ d
    Origin (before _ _) = ⊥*
    Origin (measure _ _ _ _ _) = ⊥*

    extract : ∀ {t} → base c ≡ t → Origin t
    extract p = subst Origin p refl

    build : (t : Code Γ x a n) → Origin t → base c ≡ t
    build (embedded d) = cong base
    build (before _ _) ()
    build (measure _ _ _ _ _) ()

    retract : (t : Code Γ x a n) (h : base c ≡ t) → build t (extract h) ≡ h
    retract t = J (λ t h → build t (extract h) ≡ h)
                  (cong (build (base c)) (substRefl {B = Origin} refl))

    faithful : (d : S.Cmd Γ x a) → isEquiv (cong {x = c} {y = d} base)
    faithful d = isoToEquiv (iso (cong base) extract (retract (base d))
       (J (λ d h → extract (cong base h) ≡ h) (substRefl {B = Origin} refl))) .snd
