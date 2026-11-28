{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameArchive where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; equiv-proof)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv; PathP≃Path)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd; Σ-cong-equiv-snd)
import ConversionFrame

-- The map on archives changes their index with f and transports the
-- certificate by an equivalence over that index. Compute the homotopy
-- fiber of the combined map, keeping the identification of proofs.
private
  module Over {u v a b} {U : Type u} {V : Type v} (f : U → V)
              {A : U → Type a} {B : V → Type b} (e : (x : U) → A x ≃ B (f x)) where
    act : Σ U A → Σ V B
    act (x , s) = f x , e x .fst s

    classify : (t : Σ V B) → fiber act t ≃ fiber f (fst t)
    classify (v , y) = isoToEquiv (iso unpack pack (λ _ → refl) (λ _ → refl)) ∙ₑ Σ-contractSnd unique
      where
      Part : fiber f v → Type _
      Part (x , p) = Σ[ s ∈ A x ] PathP (λ i → B (p i)) (e x .fst s) y

      unpack : fiber act (v , y) → Σ (fiber f v) Part
      unpack ((x , s) , h) = (x , (λ i → h i .fst)) , s , (λ i → h i .snd)

      pack : Σ (fiber f v) Part → fiber act (v , y)
      pack ((x , p) , s , h) = (x , s) , (λ i → p i , h i)

      unique : (d : fiber f v) → isContr (Part d)
      unique (x , p) = isOfHLevelRespectEquiv 0 (invEquiv compare)
        (equiv-proof (snd (e x ∙ₑ pathToEquiv (cong B p))) y)
        where
        compare : Part (x , p) ≃ fiber (fst (e x ∙ₑ pathToEquiv (cong B p))) y
        compare = Σ-cong-equiv-snd (λ s → PathP≃Path (λ i → B (p i)) (e x .fst s) y)

-- prefix acts on schedules. The geometric prepend is invertible and agree
-- is its computation square with reading. R, S and the certificates may
-- all have higher paths. A chosen value of agree occurs in the output.
module Recorded {u v r s} {U : Type u} {V : Type v} {R : Type r} {S : Type s}
                (prefix : U → V) (interpret : U → R) (read : V → S)
                (prepend : R ≃ S) (agree : (u : U) → read (prefix u) ≡ fst prepend (interpret u))
                (target : R) where
  proof-action : (u : U) → (interpret u ≡ target) ≃ (read (prefix u) ≡ fst prepend target)
  proof-action u = congEquiv prepend ∙ₑ compPathlEquiv (agree u)

  module Archive = Over prefix {A = λ u → interpret u ≡ target} {B = λ v → read v ≡ fst prepend target} proof-action

  merge : fiber interpret target → fiber read (fst prepend target)
  merge = Archive.act

  -- Exact matching of an archived physical path can require a higher
  -- square. Once the literal event split is specified, the remaining
  -- certificate and that square form a contractible space.
  split : (whole : fiber read (fst prepend target)) →
          fiber merge whole ≃ fiber prefix (fst whole)
  split = Archive.classify

module Schedules {x e} {X : Type x} (E : X → Type e) where
  module F = ConversionFrame.Paths E
  open F using (Point; Trip)

  module Language {r} (Raw : Point → Point → Type r)
           (read : ∀ {a b} → Raw a b → Trip a b)
           (seq : ∀ {a b c} → Raw a b → Raw b c → Raw a c)
           (law : ∀ {a b c} (s : Raw a b) (t : Raw b c) →
                  read (seq s t) ≡ F.join (read s) (read t)) where
    Archived : ∀ {a b} → Trip a b → Type _
    Archived {a} {b} = fiber (read {a} {b})

    module Cut {a b c : Point} {p : Trip a b} (seen : Archived p) (q : Trip b c) where
      square : (u : Raw b c) → read (seq (fst seen) u) ≡ F.join p (read u)
      square u = law (fst seen) u ∙ cong (λ z → F.join z (read u)) (snd seen)

      module A = Recorded (seq (fst seen)) read read (F.After.prepend p c) square q

      resume : Archived q → Archived (F.join p q)
      resume = A.merge

      -- This is the restriction on *represented* suffix interventions.
      -- Even if the full key-and-packet path can be split at any trip,
      -- the saved execution must extend the particular recorded prefix.
      realizable : (whole : Archived (F.join p q)) →
                   fiber resume whole ≃ fiber (seq (fst seen)) (fst whole)
      realizable = A.split

    module Sequential {a b c d : Point} {p : Trip a b} {q : Trip b c}
                      (first : Archived p) (second : Archived q) (r : Trip c d) where
      module BC = Cut second r
      module AB = Cut first (F.join q r)

      raw : Raw c d → Raw a d
      raw u = seq (fst first) (seq (fst second) u)

      private
        module Both = Over raw
          {A = λ u → read u ≡ r} {B = λ v → read v ≡ F.join p (F.join q r)}
          (λ u → BC.A.proof-action u ∙ₑ AB.A.proof-action (seq (fst second) u))

      -- This is the actual sequential invocation of the two retrospective
      -- editors. It also works for represented programs whose sequencing
      -- retains a syntactic bracketing.
      two-cuts : (whole : Archived (F.join p (F.join q r))) →
        fiber (λ suffix → AB.resume (BC.resume suffix)) whole ≃ fiber raw (fst whole)
      two-cuts = Both.classify
