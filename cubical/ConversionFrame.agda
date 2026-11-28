{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrame where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; fiber; equiv-proof; _∙ₑ_)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; Σ-contractSnd)

-- X indexes the keys. An E-value at the cut may itself contain a key-specific
-- command, its continuation, and dependent proof objects. A lift records how
-- that value moved along this very key path.
module Paths {x e : Level} {X : Type x} (E : X → Type e) where
  Point = Σ X E

  Lift : (a b : Point) → fst a ≡ fst b → Type e
  Lift a b p = PathP (λ i → E (p i)) (snd a) (snd b)

  Trip : Point → Point → Type (ℓ-max x e)
  Trip a b = Σ[ p ∈ (fst a ≡ fst b) ] Lift a b p

  module _ {a b c : Point} {p : fst a ≡ fst b} {q : fst b ≡ fst c} where
    paste : Lift a b p → Lift b c q → Lift a c (p ∙ q)
    paste = compPathP' {B = E} {p = p} {q = q}

    -- A square starts at the untravelled suffix; its other end is the pasted
    -- lift. Holding its right boundary fixed lets us *retrieve* the suffix.
    -- The extra face at j=1 uses the same filler as paste, which fixes the
    -- upper edge even when E has nontrivial higher paths.
    suffix-square : (l : Lift a b p) (r : Lift b c q) →
      PathP (λ j → PathP (λ i → E (compPath-filler' p q j i)) (l (~ j)) (snd c))
            r (paste l r)
    suffix-square l r j i =
      comp (λ k → E (hfill (λ k → λ { (i = i0) → p (~ j)
                                     ; (i = i1) → q k
                                     ; (j = i0) → q (i ∧ k) })
                           (inS (p (i ∨ ~ j))) k))
           (λ k → λ { (i = i0) → l (~ j)
                    ; (i = i1) → r k
                    ; (j = i0) → r (i ∧ k)
                    ; (j = i1) → compPathP'-filler {B = E} {p = p} {q = q} l r k i })
           (l (i ∨ ~ j))

    fixed-suffix : (l : Lift a b p) → Lift b c q ≃ Lift a c (p ∙ q)
    fixed-suffix l = paste l , subst isEquiv (funExt λ r → fromPathP (suffix-square l r))
      (pathToEquiv (λ j → PathP (λ i → E (compPath-filler' p q j i))
                                 (l (~ j)) (snd c)) .snd)

  join : {a b c : Point} → Trip a b → Trip b c → Trip a c
  join (p , l) (q , r) = (p ∙ q) , compPathP' {B = E} {p = p} {q = q} l r

  total : {a b : Point} → Trip a b → a ≡ b
  total (p , l) i = p i , l i

  -- Lifting the base composite and composing the two total-space paths
  -- yield the same path, including the certificate of the waiting program.
  total-join : {a b c : Point} (s : Trip a b) (t : Trip b c) →
               total (join s t) ≡ total s ∙ total t
  total-join {a} (p , l) (q , r) = cong fst (isPropSinglP
    {A = λ j → a ≡ total (q , r) j} {a = total (p , l)}
    (_ , λ j i → compPath-filler p q j i , compPathP'-filler {B = E} {p = p} {q = q} l r j i)
    (_ , compPath-filler (total (p , l)) (total (q , r))))

  -- Compare two actual schedules. The inputs can be nonconstant squares
  -- both in key space and upstairs in the stored data.
  paste-square : {a b c : Point} {u v : Trip a b} {s t : Trip b c} →
                 u ≡ v → s ≡ t → join u s ≡ join v t
  paste-square α β j = join (α j) (β j)

  -- Re-associating three pauses respects the specified associator of the
  -- keys, with a square between the composite evidence over that associator.
  associate : {a b c d : Point} (s : Trip a b) (t : Trip b c) (u : Trip c d) →
              join s (join t u) ≡ join (join s t) u
  associate {a} {b} {c} {d} (p , l) (q , m) (r , n) j =
    assoc p q r j ,
    compPathP' {B = E} {p = compPath-filler p q j} {q = compPath-filler' q r (~ j)}
      (compPathP'-filler {B = E} {p = p} {q = q} l m j)
      (suffix-square {a = b} {b = c} {c = d} {p = q} {q = r} m n (~ j))

  module After {a b : Point} (past : Trip a b) (c : Point) where
    prepend : Trip b c ≃ Trip a c
    prepend =
      Σ-cong-equiv-snd (λ q → fixed-suffix {a = a} {b = b} {c = c}
                                            {p = fst past} {q = q} (snd past))
      ∙ₑ Σ-cong-equiv-fst {B = Lift a c} (compPathlEquiv (fst past))

    -- Run a resident intervention at b. It can preserve a path under a
    -- chosen instrument, or supply an arbitrary proof whose type depends
    -- on both the path and the whole dependent lift.
    surviving : ∀ {o} (Accept : Trip a c → Type o) →
                (Σ[ future ∈ Trip b c ] Accept (join past future)) ≃
                (Σ[ complete ∈ Trip a c ] Accept complete)
    surviving Accept = Σ-cong-equiv-fst {B = Accept} prepend

    exact-remainder : (complete : Trip a c) →
                      isContr (fiber (join past) complete)
    exact-remainder = equiv-proof (snd prepend)

  -- A screenshot that promises to finish a specific lifted path has to
  -- carry the equality with that path. The midpoint is fixed by its caller.
  -- Quantifying it away would lose the question of what an editor there sees.
  Paused : {a c : Point} → (b : Point) → Trip a c → Type (ℓ-max x e)
  Paused {a} {c} b whole =
    Σ[ past ∈ Trip a b ] fiber (join past) whole

  checkpoint-origins : {a c : Point} (b : Point) (whole : Trip a c) →
                       Paused b whole ≃ Trip a b
  checkpoint-origins {c = c} b whole =
    Σ-contractSnd (λ past → After.exact-remainder past c whole)

  -- Advance an existing pause through a specified part t of the suffix,
  -- keeping the original archival equality. Each composition is of lifts,
  -- so its second coordinate is a dependent square of stored evidence.
  advance : {a b c d : Point} {whole : Trip a d}
            (s : Trip a b) (t : Trip b c) (u : Trip c d) →
            join s (join t u) ≡ whole → Paused c whole
  advance s t u seal = join s t , u , sym (associate s t u) ∙ seal

  fixed-obligations : ∀ {o} {a b c : Point} {p : fst a ≡ fst b} {q : fst b ≡ fst c}
                      (l : Lift a b p) (Accept : Lift a c (p ∙ q) → Type o) →
                      (Σ[ r ∈ Lift b c q ] Accept (paste {a = a} {b} {c} {p} {q} l r)) ≃
                      Σ (Lift a c (p ∙ q)) Accept
  fixed-obligations {a = a} {b} {c} {p} {q} l Accept =
    Σ-cong-equiv-fst {B = Accept} (fixed-suffix {a = a} {b} {c} {p} {q} l)
