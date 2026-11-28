{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingMerge where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; secEq; equiv-proof; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv; invIso)
open import Cubical.Data.Sigma.Properties using (Σ-cong-iso-fst; Σ-cong-equiv-fst; Σ-cong-equiv-snd; Σ-contractFst; ≃-×)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import ConversionSyntaxEditing as E
open E using (Script; stop; inspect)

infixr 20 _∪_

_∪_ : Script → Script → Script
stop ∪ t = t
inspect l r n ∪ stop = inspect l r n
inspect l r n ∪ inspect l′ r′ n′ = inspect (l ∪ l′) (r ∪ r′) (n ∪ n′)

infixr 21 _∩_

_∩_ : Script → Script → Script
stop ∩ t = stop
inspect l r n ∩ stop = stop
inspect l r n ∩ inspect l′ r′ n′ = inspect (l ∩ l′) (r ∩ r′) (n ∩ n′)

private
  Pull : ∀ {u} {A B C : Type u} → (A → C) → (B → C) → Type u
  Pull {A = A} {B} f g = Σ[ a ∈ A ] Σ[ b ∈ B ] (f a ≡ g b)

  -- A path in a dependent pair first compares headers. With the left
  -- header fixed, the choice of a right header and its path is contractible.
  dependent-pull : ∀ {u} {H : Type u} {A B C : H → Type u}
    (f : (h : H) → A h → C h) (g : (h : H) → B h → C h) →
    (Σ[ h ∈ H ] Pull (f h) (g h)) ≃
    Pull (λ (a : Σ H A) → fst a , f (fst a) (snd a))
         (λ (b : Σ H B) → fst b , g (fst b) (snd b))
  dependent-pull {H = H} {A} {B} {C} f g =
    Σ-cong-equiv-snd (λ h → Σ-cong-equiv-snd (λ a → invEquiv
      (Σ-contractFst {B = λ (v : singl h) → Σ[ b ∈ B (fst v) ]
        PathP (λ i → C (snd v i)) (f h a) (g (fst v) b)} (isContrSingl h))))
    ∙ₑ isoToEquiv (iso
      (λ { (h , a , (k , p) , b , q) → (h , a) , (k , b) , λ i → p i , q i })
      (λ { ((h , a) , (k , b) , e) → h , a , (k , cong fst e) , b , λ i → snd (e i) })
      (λ _ → refl) (λ _ → refl))

  pair-pull : ∀ {u} {A B C D E G : Type u} (f : A → C) (g : B → C) (f′ : D → G) (g′ : E → G) →
    (Pull f g × Pull f′ g′) ≃
    Pull (λ (a : A × D) → f (fst a) , f′ (snd a)) (λ (b : B × E) → g (fst b) , g′ (snd b))
  pair-pull f g f′ g′ = isoToEquiv (iso
    (λ { ((a , b , p) , (a′ , b′ , q)) → (a , a′) , (b , b′) , λ i → p i , q i })
    (λ { ((a , a′) , (b , b′) , e) → (a , b , cong fst e) , a′ , b′ , cong snd e })
    (λ _ → refl) (λ _ → refl))

  point : ∀ {u} → Unit* {u}
  point = tt*

  left-hole : ∀ {u} {B : Type u} → B ≃ Pull (λ (_ : Unit* {u}) → point {u}) (λ (_ : B) → tt*)
  left-hole = isoToEquiv (iso (λ b → tt* , b , refl) (λ z → fst (snd z)) (λ _ → refl) (λ _ → refl))

  right-hole : ∀ {u} {A : Type u} → A ≃ Pull (λ (_ : A) → point {u}) (λ (_ : Unit* {u}) → tt*)
  right-hole = isoToEquiv (iso (λ a → a , tt* , refl) fst (λ _ → refl) (λ _ → refl))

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
    data Header {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
      finalH : ∀ {v} → Tm G (λ g → A (x g)) v → Header Γ x A
      branchH : ∀ {f} → Tm G (λ _ → Flag) f → Header Γ x A
      requestH : ∀ {q w y} (key : Tm G (λ _ → X) q) → Tm G (λ g → F (gate (x g) (q g))) w →
        Tm (Σ G (λ g → F (q g))) (λ _ → X) y → Header Γ x A

    Kids : ∀ {G} {Γ : Con G} {x A} → Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ) →
      (∀ {D} (Δ : Con D) → (D → X) → Type (ℓ-suc ℓ)) → Header Γ x A → Type (ℓ-suc ℓ)
    Kids L R N (finalH _) = Unit*
    Kids L R N (branchH _) = L × R
    Kids {Γ = Γ} L R N (requestH q w r) = N (extend Γ (evidence q)) (C.M.meaning r)

    Layer : ∀ {G} (Γ : Con G) (x : G → X) (A : X → Type ℓ) →
      Script → Script → Script → Type (ℓ-suc ℓ)
    Layer Γ x A l r n = Σ (Header Γ x A)
      (Kids (Doc Γ x A l) (Doc Γ x A r) (λ Δ z → Doc Δ z A n))

    pattern ending v = finalH v , tt*
    pattern branching f a b = branchH f , a , b
    pattern asking q w y k = requestH q w y , k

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

  side : Bool → Script → Script → Script
  side true s t = s
  side false s t = t

  -- At a shared header, its path transports the entire dependent request
  -- scope. Ordinary dependent pairs expose that path for the intersection
  -- calculation; the original document type is recovered below.
  private
    Rep : ∀ {G} (Γ : Con G) (x : G → X) (A : X → Type ℓ) → Script → Type (ℓ-suc ℓ)
    Rep Γ x A stop = Unit*
    Rep Γ x A (inspect l r n) = Σ (Header Γ x A)
      (Kids (Rep Γ x A l) (Rep Γ x A r) (λ Δ z → Rep Δ z A n))

    encode : ∀ {G} {Γ : Con G} {x A s} → Doc Γ x A s → Rep Γ x A s
    encode hole = tt*
    encode (end v) = ending v
    encode (fork f a b) = branching f (encode a) (encode b)
    encode (ask q w y k) = asking q w y (encode k)

    decode : ∀ {G} {Γ : Con G} {x A} (s : Script) → Rep Γ x A s → Doc Γ x A s
    decode stop _ = hole
    decode (inspect l r n) (ending v) = end v
    decode (inspect l r n) (branching f a b) = fork f (decode l a) (decode r b)
    decode (inspect l r n) (asking q w y k) = ask q w y (decode n k)

    decode-encode : ∀ {G} {Γ : Con G} {x A s} (d : Doc Γ x A s) → decode s (encode d) ≡ d
    decode-encode hole = refl
    decode-encode (end _) = refl
    decode-encode (fork f a b) = cong₂ (fork f) (decode-encode a) (decode-encode b)
    decode-encode (ask q w y k) = cong (ask q w y) (decode-encode k)

    encode-decode : ∀ {G} {Γ : Con G} {x A} (s : Script) (v : Rep Γ x A s) → encode (decode s v) ≡ v
    encode-decode stop _ = refl
    encode-decode (inspect l r n) (ending v) = refl
    encode-decode (inspect l r n) (branching f a b) i = branching f (encode-decode l a i) (encode-decode r b i)
    encode-decode (inspect l r n) (asking q w y k) i = asking q w y (encode-decode n k i)

    encode≃ : ∀ {G} {Γ : Con G} {x A} (s : Script) → Doc Γ x A s ≃ Rep Γ x A s
    encode≃ s = isoToEquiv (iso encode (decode s) (encode-decode s) decode-encode)

    children : ∀ {G} {Γ : Con G} {x A} → Script → Script → Script → Header Γ x A → Type (ℓ-suc ℓ)
    children {Γ = Γ} {x} {A} l r n = Kids (Rep Γ x A l) (Rep Γ x A r) (λ Δ z → Rep Δ z A n)

    mapKids : ∀ {G} {Γ : Con G} {x A l r n l′ r′ n′}
      (yes : Rep Γ x A l → Rep Γ x A l′) (no : Rep Γ x A r → Rep Γ x A r′)
      (next : ∀ {D} (Δ : Con D) (z : D → X) → Rep Δ z A n → Rep Δ z A n′)
      (h : Header Γ x A) → children l r n h → children l′ r′ n′ h
    mapKids y n k (finalH _) _ = tt*
    mapKids y n k (branchH _) (a , b) = y a , n b
    mapKids {Γ = Γ} y n k (requestH q w route) v = k (extend Γ (evidence q)) (C.M.meaning route) v

    mutual
      trim : ∀ {G} {Γ : Con G} {x A} (s t : Script) (which : Bool) →
        Rep Γ x A (side which s t) → Rep Γ x A (s ∩ t)
      trim stop _ _ _ = tt*
      trim (inspect _ _ _) stop _ _ = tt*
      trim (inspect l r n) (inspect l′ r′ n′) true (h , u) = h , trimKids l r n l′ r′ n′ true h u
      trim (inspect l r n) (inspect l′ r′ n′) false (h , u) = h , trimKids l r n l′ r′ n′ false h u

      trimKids : ∀ {G} {Γ : Con G} {x A} (l r n l′ r′ n′ : Script) (which : Bool) (h : Header Γ x A) →
        children (side which l l′) (side which r r′) (side which n n′) h →
        children (l ∩ l′) (r ∩ r′) (n ∩ n′) h
      trimKids {Γ = Γ} {x} {A} l r n l′ r′ n′ i = mapKids
        {Γ = Γ} {x} {A} {side i l l′} {side i r r′} {side i n n′} {l ∩ l′} {r ∩ r′} {n ∩ n′}
        (trim {Γ = Γ} {x} {A} l l′ i) (trim {Γ = Γ} {x} {A} r r′ i)
        (λ Δ z → trim {Γ = Δ} {z} {A} n n′ i)

    -- The pullback of inspected documents is computed fiberwise over one
    -- common header. A fork requires both child pullbacks and a request
    -- continues at the particular context stored in its header.
    rep-pullback : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
      Rep Γ x A (s ∪ t) ≃ Pull (trim {Γ = Γ} {x} {A} s t true) (trim {Γ = Γ} {x} {A} s t false)
    rep-pullback stop _ = left-hole
    rep-pullback (inspect _ _ _) stop = right-hole
    rep-pullback {Γ = Γ} {x} {A} (inspect l r n) (inspect l′ r′ n′) =
      Σ-cong-equiv-snd at-header ∙ₑ dependent-pull (step true) (step false)
      where
      step = trimKids {Γ = Γ} {x} {A} l r n l′ r′ n′
      at-header : (h : Header Γ x A) →
        children (l ∪ l′) (r ∪ r′) (n ∪ n′) h ≃ Pull (step true h) (step false h)
      at-header (finalH _) = left-hole
      at-header (branchH _) =
        ≃-× (rep-pullback {Γ = Γ} {x} {A} l l′) (rep-pullback {Γ = Γ} {x} {A} r r′)
        ∙ₑ pair-pull (trim {Γ = Γ} {x} {A} l l′ true) (trim {Γ = Γ} {x} {A} l l′ false)
                     (trim {Γ = Γ} {x} {A} r r′ true) (trim {Γ = Γ} {x} {A} r r′ false)
      at-header (requestH q w y) = rep-pullback {Γ = extend Γ (evidence q)} {C.M.meaning y} {A} n n′

  -- Each document is read independently up to the intersection script.
  shared : ∀ {G} {Γ : Con G} {x A} (s t : Script) (which : Bool) →
    Doc Γ x A (side which s t) → Doc Γ x A (s ∩ t)
  shared {Γ = Γ} {x} {A} s t i d = decode (s ∩ t) (trim {Γ = Γ} {x} {A} s t i (encode d))

  intersection : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
    Doc Γ x A (s ∪ t) ≃
    (Σ[ a ∈ Doc Γ x A s ] Σ[ b ∈ Doc Γ x A t ] (shared s t true a ≡ shared s t false b))
  intersection {Γ = Γ} {x} {A} s t = encode≃ (s ∪ t) ∙ₑ rep-pullback s t
    ∙ₑ isoToEquiv pair-up
    ∙ₑ isoToEquiv (invIso (Σ-cong-iso-fst {B = λ z → f (fst z) ≡ g (snd z)} both))
    ∙ₑ Σ-cong-equiv-snd (λ _ → congEquiv at-meet)
    ∙ₑ isoToEquiv (invIso pair-up)
    where
    f = trim {Γ = Γ} {x} {A} s t true
    g = trim {Γ = Γ} {x} {A} s t false
    at-meet = isoToEquiv (iso (decode {Γ = Γ} {x} {A} (s ∩ t)) encode decode-encode (encode-decode (s ∩ t)))
    pair-up : ∀ {j} {U V : Type j} {B : U → V → Type j} →
      Cubical.Foundations.Isomorphism.Iso (Σ[ u ∈ U ] Σ[ v ∈ V ] B u v) (Σ[ z ∈ U × V ] B (fst z) (snd z))
    pair-up = iso (λ { (u , v , e) → (u , v) , e }) (λ { ((u , v) , e) → u , v , e }) (λ _ → refl) (λ _ → refl)
    both = iso (λ { (a , b) → encode a , encode b })
      (λ { (a , b) → decode {Γ = Γ} {x} {A} s a , decode {Γ = Γ} {x} {A} t b })
      (λ { (a , b) i → encode-decode s a i , encode-decode t b i })
      (λ { (a , b) i → decode-encode a i , decode-encode b i })

  private
    rep-views : ∀ {G} {Γ : Con G} {x A} (s t : Script) →
      Rep Γ x A (s ∪ t) → Rep Γ x A s × Rep Γ x A t
    rep-views {Γ = Γ} {x} {A} s t v = fst z , fst (snd z)
      where z = fst (rep-pullback {Γ = Γ} {x} {A} s t) v

    read-both : ∀ {G} {Γ : Con G} {x A} (s t : Script) (b : Body Γ x A) →
      rep-views {Γ = Γ} {x} {A} s t (encode (fst (C.cut (s ∪ t) b))) ≡
      (encode (fst (C.cut s b)) , encode (fst (C.cut t b)))
    read-both stop t body = refl
    read-both (inspect _ _ _) stop body = refl
    read-both (inspect l r n) (inspect l′ r′ n′) (C.M.finish _) = refl
    read-both (inspect l r n) (inspect l′ r′ n′) (C.M.choose f k) =
      cong₂ (λ u v → branching f (fst u) (fst v) , branching f (snd u) (snd v))
        (read-both l l′ (k true)) (read-both r r′ (k false))
    read-both (inspect l r n) (inspect l′ r′ n′) (C.M.demand q w y k) =
      cong (λ z → asking q w y (fst z) , asking q w y (snd z)) (read-both n n′ k)

  audit-left : ∀ {G} {Γ : Con G} {x A} (s t : Script) (b : Body Γ x A) →
    fst (fst (intersection s t) (fst (C.cut (s ∪ t) b))) ≡ fst (C.cut s b)
  audit-left s t b = cong (λ v → decode s (fst v)) (read-both s t b) ∙ decode-encode (fst (C.cut s b))

  audit-right : ∀ {G} {Γ : Con G} {x A} (s t : Script) (b : Body Γ x A) →
    fst (snd (fst (intersection s t) (fst (C.cut (s ∪ t) b)))) ≡ fst (C.cut t b)
  audit-right s t b = cong (λ v → decode t (snd v)) (read-both s t b) ∙ decode-encode (fst (C.cut t b))

  shared-cut : ∀ {G} {Γ : Con G} {x A} (s t : Script) (i : Bool) (b : Body Γ x A) →
    shared s t i (fst (C.cut (side i s t) b)) ≡ fst (C.cut (s ∩ t) b)
  shared-cut stop t i b = refl
  shared-cut (inspect _ _ _) stop i b = refl
  shared-cut (inspect l r n) (inspect l′ r′ n′) true (C.M.finish _) = refl
  shared-cut (inspect l r n) (inspect l′ r′ n′) false (C.M.finish _) = refl
  shared-cut (inspect l r n) (inspect l′ r′ n′) true (C.M.choose f k) =
    cong₂ (fork f) (shared-cut l l′ true (k true)) (shared-cut r r′ true (k false))
  shared-cut (inspect l r n) (inspect l′ r′ n′) false (C.M.choose f k) =
    cong₂ (fork f) (shared-cut l l′ false (k true)) (shared-cut r r′ false (k false))
  shared-cut (inspect l r n) (inspect l′ r′ n′) true (C.M.demand q w y k) =
    cong (ask q w y) (shared-cut n n′ true k)
  shared-cut (inspect l r n) (inspect l′ r′ n′) false (C.M.demand q w y k) =
    cong (ask q w y) (shared-cut n n′ false k)

  module Seam {G} {Γ : Con G} {x A} (s t : Script) where
    Agreements = Σ[ a ∈ Doc Γ x A s ] Σ[ b ∈ Doc Γ x A t ]
      (shared s t true a ≡ shared s t false b)

    stitch : Agreements → Doc Γ x A (s ∪ t)
    stitch = invEq (intersection s t)

    -- The supplied seam itself is recovered, even if its endpoints admit
    -- several different paths. No decision procedure on term equality is used.
    recover-seam : (a : Agreements) → fst (intersection s t) (stitch a) ≡ a
    recover-seam = secEq (intersection s t)

    completions : (Σ[ a ∈ Agreements ] Fill (stitch a)) ≃ Body Γ x A
    completions = Σ-cong-equiv-fst {B = Fill} (invEquiv (intersection s t)) ∙ₑ invEquiv (C.decompose (s ∪ t))

    inspect-both : Body Γ x A → Agreements
    inspect-both b = fst (intersection s t) (fst (C.cut (s ∪ t) b))

    -- For these particular input documents and this chosen seam, the type
    -- of realizations is equivalent to the type of admissible fillings.
    -- This applies even when no resident realizes the uninspected holes.
    realizations : (a : Agreements) → fiber inspect-both a ≃ Fill (stitch a)
    realizations a = Σ-cong-equiv-fst {B = λ d → observe (fst d) ≡ a} (C.decompose (s ∪ t))
      ∙ₑ isoToEquiv (iso (λ { ((d , u) , p) → (d , p) , u }) (λ { ((d , p) , u) → (d , u) , p })
                          (λ _ → refl) (λ _ → refl))
      ∙ₑ Σ-contractFst {B = λ z → Fill (fst z)} (equiv-proof (snd (intersection s t)) a)
      where observe = fst (intersection {Γ = Γ} {x} {A} s t)
