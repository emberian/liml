{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingMerge where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (true; false)
import ConversionSyntaxEditing as E
open E using (Script; stop; inspect)

infixr 20 _∪_

_∪_ : Script → Script → Script
stop ∪ t = t
inspect l r n ∪ stop = inspect l r n
inspect l r n ∪ inspect l′ r′ n′ = inspect (l ∪ l′) (r ∪ r′) (n ∪ n′)

module At {ℓ} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module C = E.At X F gate
  open C using (Doc; hole; end; fork; ask; Fill; reclose; Image)
  open C.M using (Con; Tm; Flag; extend; evidence; Body)

  -- A proof relates the two actual documents. The shared label of a
  -- fork includes its discriminator; a request label includes the three
  -- typed terms determining the context in which comparison continues.
  -- The indices admit transport along paths of any of these fields.
  data Agree {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ} :
      ∀ {s t} → Doc Γ x A s → Doc Γ x A t → Type (ℓ-suc ℓ) where
    skipL : ∀ {t} (d : Doc Γ x A t) → Agree hole d
    skipR : ∀ {l r n} (d : Doc Γ x A (inspect l r n)) → Agree d hole
    returned : ∀ {l r n l′ r′ n′ u} (v : Tm G (λ g → A (x g)) u) →
      Agree (end {yes = l} {r} {n} v) (end {yes = l′} {r′} {n′} v)
    forked : ∀ {l r n l′ r′ n′ f} (flag : Tm G (λ _ → Flag) f)
      {a : Doc Γ x A l} {b : Doc Γ x A r} {a′ : Doc Γ x A l′} {b′ : Doc Γ x A r′} →
      Agree a a′ → Agree b b′ →
      Agree (fork {next = n} flag a b) (fork {next = n′} flag a′ b′)
    requested : ∀ {l r n l′ r′ n′ q w y}
      (key : Tm G (λ _ → X) q) (permit : Tm G (λ g → F (gate (x g) (q g))) w)
      (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y)
      {k : Doc (extend Γ (evidence key)) y A n} {k′ : Doc (extend Γ (evidence key)) y A n′} →
      Agree k k′ → Agree (ask {yes = l} {r} key permit route k) (ask {yes = l′} {r′} key permit route k′)

  Meeting : ∀ {G} (Γ : Con G) (x : G → X) (A : X → Type ℓ) → Script → Script → Type (ℓ-suc ℓ)
  Meeting Γ x A s t = Σ[ a ∈ Doc Γ x A s ] Σ[ b ∈ Doc Γ x A t ] Agree a b

  -- Every subtree seen by either author survives. Hidden subtrees remain
  -- holes and their residual programs are supplied only when closing.
  merge : ∀ {G} {Γ : Con G} {x A s t} {a : Doc Γ x A s} {b : Doc Γ x A t} →
    Agree a b → Doc Γ x A (s ∪ t)
  merge (skipL d) = d
  merge (skipR d) = d
  merge (returned v) = end v
  merge (forked f p q) = fork f (merge p) (merge q)
  merge (requested k w y p) = ask k w y (merge p)

  private
    joinFork : ∀ {G} {Γ : Con G} {x A l r n l′ r′ n′ f} (flag : Tm G (λ _ → Flag) f) →
      Meeting Γ x A l l′ → Meeting Γ x A r r′ → Meeting Γ x A (inspect l r n) (inspect l′ r′ n′)
    joinFork f (a , a′ , p) (b , b′ , q) = fork f a b , fork f a′ b′ , forked f p q

    joinAsk : ∀ {G} {Γ : Con G} {x A l r n l′ r′ n′ q w y}
      (key : Tm G (λ _ → X) q) (permit : Tm G (λ g → F (gate (x g) (q g))) w)
      (route : Tm (Σ G (λ g → F (q g))) (λ _ → X) y) →
      Meeting (extend Γ (evidence key)) y A n n′ → Meeting Γ x A (inspect l r n) (inspect l′ r′ n′)
    joinAsk k w y (a , b , p) = ask k w y a , ask k w y b , requested k w y p

  -- Inspect an indexed document through a single ordinary layer. Its
  -- eliminator also computes on transported documents without having to
  -- assume injectivity of an inspection-script constructor in a match.
  private
    data Layer {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ) (l r n : Script) :
        Type (ℓ-suc ℓ) where
      ending : ∀ {v} → Tm G (λ g → A (x g)) v → Layer Γ x A l r n
      branching : ∀ {f} → Tm G (λ _ → Flag) f →
        Doc Γ x A l → Doc Γ x A r → Layer Γ x A l r n
      asking : ∀ {q w y} (key : Tm G (λ _ → X) q) → Tm G (λ g → F (gate (x g) (q g))) w →
        Tm (Σ G (λ g → F (q g))) (λ _ → X) y →
        Doc (extend Γ (evidence key)) y A n → Layer Γ x A l r n

    View : ∀ {G} (Γ : Con G) (x : G → X) (A : X → Type ℓ) → Script → Type (ℓ-suc ℓ)
    View Γ x A stop = Unit*
    View Γ x A (inspect l r n) = Layer Γ x A l r n

    unroll : ∀ {G} {Γ : Con G} {x A s} → Doc Γ x A s → View Γ x A s
    unroll hole = tt*
    unroll (end v) = ending v
    unroll (fork f a b) = branching f a b
    unroll (ask q w y d) = asking q w y d

    roll : ∀ {G} {Γ : Con G} {x A} (s : Script) → View Γ x A s → Doc Γ x A s
    roll stop _ = hole
    roll (inspect _ _ _) (ending v) = end v
    roll (inspect _ _ _) (branching f a b) = fork f a b
    roll (inspect _ _ _) (asking q w y d) = ask q w y d

    roll-unroll : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → roll s (unroll d) ≡ d
    roll-unroll hole = refl
    roll-unroll (end _) = refl
    roll-unroll (fork _ _ _) = refl
    roll-unroll (ask _ _ _ _) = refl

  separate : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
    Doc Γ x A (s ∪ t) → Meeting Γ x A s t
  separate stop t d = hole , d , skipL d
  separate (inspect l r n) stop d = d , hole , skipR d
  separate (inspect l r n) (inspect l′ r′ n′) d with unroll d
  ... | ending v = end v , end v , returned v
  ... | branching f a b = joinFork f (separate l l′ a) (separate r r′ b)
  ... | asking k w y k′ = joinAsk k w y (separate n n′ k′)

  unite : ∀ {G} {Γ : Con G} {x A s t} → Meeting Γ x A s t → Doc Γ x A (s ∪ t)
  unite (_ , _ , p) = merge p

  separate-merge : ∀ {G} {Γ : Con G} {x A s t} {a : Doc Γ x A s} {b : Doc Γ x A t}
    (p : Agree a b) → separate s t (merge p) ≡ (a , b , p)
  separate-merge (skipL _) = refl
  separate-merge (skipR _) = refl
  separate-merge (returned _) = refl
  separate-merge (forked f p q) = cong₂ (joinFork f) (separate-merge p) (separate-merge q)
  separate-merge (requested k w y p) = cong (joinAsk k w y) (separate-merge p)

  merge-separate : ∀ {G} {Γ : Con G} {x A} (s t : Script) (d : Doc Γ x A (s ∪ t)) →
    unite (separate s t d) ≡ d
  merge-separate stop t d = refl
  merge-separate (inspect l r n) stop d = refl
  merge-separate {Γ = Γ} {x} {A} s@(inspect l r n) t@(inspect l′ r′ n′) d =
    cong (λ h → unite (separate s t h)) (sym (roll-unroll d)) ∙ at-layer (unroll d) ∙ roll-unroll d
    where
    at-layer : (v : Layer Γ x A (l ∪ l′) (r ∪ r′) (n ∪ n′)) →
      unite (separate s t (roll (s ∪ t) v)) ≡ roll (s ∪ t) v
    at-layer (ending v) = refl
    at-layer (branching f a b) = cong₂ (fork f) (merge-separate l l′ a) (merge-separate r r′ b)
    at-layer (asking q w y k) = cong (ask q w y) (merge-separate n n′ k)

  matching : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
    Doc Γ x A (s ∪ t) ≃ Meeting Γ x A s t
  matching s t = isoToEquiv (iso (separate s t) unite
    (λ { (a , b , p) → separate-merge p }) (merge-separate s t))

  -- Run the two scripts independently on an arbitrary authored resident.
  -- Their agreement is obtained by reading the program, never by comparing
  -- its terms for decidable equality.
  common : ∀ {G} {Γ : Con G} {x A} (s t : Script) (b : Body Γ x A) →
    Agree (fst (C.cut s b)) (fst (C.cut t b))
  common stop t b = skipL _
  common (inspect _ _ _) stop b = skipR _
  common (inspect l r n) (inspect l′ r′ n′) (C.M.finish v) = returned v
  common (inspect l r n) (inspect l′ r′ n′) (C.M.choose f k) =
    forked f (common l l′ (k true)) (common r r′ (k false))
  common (inspect l r n) (inspect l′ r′ n′) (C.M.demand q w y k) = requested q w y (common n n′ k)

  separate-cut : ∀ {G} {Γ : Con G} {x A} (s t : Script) (b : Body Γ x A) →
    separate s t (fst (C.cut (s ∪ t) b)) ≡ (fst (C.cut s b) , fst (C.cut t b) , common s t b)
  separate-cut stop t b = refl
  separate-cut (inspect _ _ _) stop b = refl
  separate-cut (inspect l r n) (inspect l′ r′ n′) (C.M.finish v) = refl
  separate-cut (inspect l r n) (inspect l′ r′ n′) (C.M.choose f k) =
    cong₂ (joinFork f) (separate-cut l l′ (k true)) (separate-cut r r′ (k false))
  separate-cut (inspect l r n) (inspect l′ r′ n′) (C.M.demand q w y k) =
    cong (joinAsk q w y) (separate-cut n n′ k)

  -- The reconstructed resident recovers the supplied agreement, including
  -- its path evidence, when both original scripts are rerun independently.
  replay : ∀ {G} {Γ : Con G} {x A s t} {a : Doc Γ x A s} {b : Doc Γ x A t}
    (p : Agree a b) (u : Fill (merge p)) →
    let resident = reclose (merge p) u in
    (fst (C.cut s resident) , fst (C.cut t resident) , common s t resident) ≡ (a , b , p)
  replay {s = s} {t} p u =
    sym (separate-cut s t (reclose (merge p) u))
    ∙ cong (λ z → separate s t (fst z)) (C.cut-reclose (merge p) u)
    ∙ separate-merge p

  -- All original programs are recovered from exactly one compatible
  -- pair together with code for the still-uninspected subtrees.
  complete : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
    (Σ[ m ∈ Meeting Γ x A s t ] Fill (unite m)) ≃ Body Γ x A
  complete s t = Σ-cong-equiv-fst {B = Fill}
    (isoToEquiv (iso unite (separate s t) (merge-separate s t) (λ { (_ , _ , p) → separate-merge p })))
    ∙ₑ invEquiv (C.decompose (s ∪ t))
