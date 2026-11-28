{-# OPTIONS --cubical --safe --guardedness #-}
module PureSourceTermination where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
import Cubical.Data.Empty.Base as Empty
open import Cubical.Induction.WellFounded using (Acc; acc)
import DependentSyntax
import PureSourceErasure
import PureWeakNormalization as W
import PureGeneratedSteps
import PureForwardSimulation

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) where
  open DependentSyntax.Language X F
  open PureForwardSimulation.At X F public using (as-generated; forward-step; all-source-reductions-terminate; source-step-bound)
  open PureSourceErasure.At X F public using (erase)
  module Gen = PureGeneratedSteps.At X F
  open Gen public using (Typed; Pred; Steps; done; step; normalization; old-trace; length-bound)
  private variable
    G : Type ℓ
    A : Fam G
    u : Section A

  normalize-erasure : (t : Tm G A u) → W.Result (erase t)
  normalize-erasure t = W.normalize (erase t)

  IsNormal : Typed G A → Type (ℓ-suc (ℓ-suc ℓ))
  IsNormal t = (u : Typed _ _) → Pred u t → Empty.⊥

  TypedResult : Typed G A → Type (ℓ-suc (ℓ-suc ℓ))
  TypedResult {G = G} {A = A} t =
    Σ[ u ∈ Typed G A ] Σ[ trace ∈ Steps (snd t) (snd u) ] IsNormal u

  Progress : Typed G A → Type (ℓ-suc (ℓ-suc ℓ))
  Progress {G = G} {A = A} t = IsNormal t ⊎ (Σ[ u ∈ Typed G A ] (Pred u t))

  -- A raw match at app(lam A b,x) sees a lambda tag. A typed match must
  -- also align the lambda's family (λ g → (x : A g) → B (g , x))
  -- with the application's expected family. Agda's dependent splitter gets
  -- stuck on that equation between semantic indices. The erased normalizer
  -- alone therefore supplies no typed progress witness here.
  -- Any certified typed scheduler may use the same accessibility proof.
  normalize-with : ((t : Typed G A) → Progress t) → (t : Typed G A) → TypedResult t
  normalize-with {G = G} {A = A} choose t = go t (normalization t)
    where
    go : (t : Typed G A) → Acc Pred t → TypedResult t
    go t (acc rec) with choose t
    ... | inl nf = t , done , nf
    ... | inr (u , e) with go u (rec u e)
    ...   | v , trace , nf = v , step e trace , nf

  -- No decision procedure for equality of semantic indices or classical
  -- eliminator is used. Double negation is recorded in the result type.
  cannot-refute-typed-normalization : (t : Typed G A) → (TypedResult t → Empty.⊥) → Empty.⊥
  cannot-refute-typed-normalization {G = G} {A = A} t = go t (normalization t)
    where
    go : (t : Typed G A) → Acc Pred t → (TypedResult t → Empty.⊥) → Empty.⊥
    go t (acc rec) denies = denies (t , done , normal)
      where
      normal : IsNormal t
      normal u e =
        go u (rec u e) (λ { (v , trace , nf) → denies (v , step e trace , nf) })

  erased-normal-is-typed-normal : (t : Typed G A) → W.Normal (erase (snd t)) → IsNormal t
  erased-normal-is-typed-normal t q u e = q (erase (snd u)) (Gen.simulate e)

  -- A front end with explicit binder formation evidence can supply this
  -- smaller interface. The scheduler selects a raw head contraction and
  -- asks for a single well-typed reconstruction of that named contraction.
  record ReconstructionOf (t : Typed G A) (v : W.Term)
    (redex : W.Edge (erase (snd t)) v) : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      next : Typed G A
      certificate : Pred next t
      boundary : erase (snd next) ≡ v
      -- Two contractions may share endpoints. Match their rule proofs too.
      same-rule : PathP (λ i → W.Edge (erase (snd t)) (boundary i))
                        (lower (certificate Gen.Raw Gen.erased)) redex
  open ReconstructionOf

  Reconstruction : (G : Type ℓ) → Fam G → Type (ℓ-suc (ℓ-suc ℓ))
  Reconstruction G A = (t : Typed G A) (v : W.Term) (r : W.Edge (erase (snd t)) v)
                      → ReconstructionOf t v r

  data MatchedTrace {G : Type ℓ} {A : Fam G} (t : Typed G A) : Typed G A → Type (ℓ-suc (ℓ-suc ℓ)) where
    end : MatchedTrace t t
    fire : {n : Typed G A} {v : W.Term} (r : W.Edge (erase (snd t)) v)
      (w : ReconstructionOf t v r) → MatchedTrace (next w) n → MatchedTrace t n

  source-trace : {t n : Typed G A} → MatchedTrace t n → Steps (snd t) (snd n)
  source-trace end = done
  source-trace (fire _ w tail) = step (certificate w) (source-trace tail)

  raw-trace : {t n : Typed G A} → MatchedTrace t n → W.Star (erase (snd t)) (erase (snd n))
  raw-trace end = W.stop
  raw-trace {t = t} (fire r w tail) =
    W.step (subst (erase (snd t) W.↝_) (sym (boundary w)) (W.offered r)) (raw-trace tail)

  source-sites : {t n : Typed G A} → MatchedTrace t n → List ℕ
  source-sites end = []
  source-sites (fire r w tail) =
    W.site (lower (certificate w Gen.Raw Gen.erased)) ∷ source-sites tail

  selected-sites : {t n : Typed G A} → MatchedTrace t n → List ℕ
  selected-sites end = []
  selected-sites (fire r w tail) = W.site r ∷ selected-sites tail

  same-sites : {t n : Typed G A} (trace : MatchedTrace t n) → source-sites trace ≡ selected-sites trace
  same-sites end = refl
  same-sites (fire r w tail) i = W.site (same-rule w i) ∷ same-sites tail i

  record MatchedResult (t : Typed G A) : Type (ℓ-suc (ℓ-suc ℓ)) where
    constructor matched
    field
      target : Typed G A
      trace : MatchedTrace t target
      raw-normal : W.Normal (erase (snd target))

  normalize-reconstructing : Reconstruction G A → (t : Typed G A) → MatchedResult t
  normalize-reconstructing {G = G} {A = A} rebuild t = go t (normalization t)
    where
    go : (t : Typed G A) → Acc Pred t → MatchedResult t
    go t (acc rec) with W.anyMember (W.choices (erase (snd t)))
    ... | inr nf = matched t end nf
    ... | inl (v , raw) =
      let r = W.step-edge {erase (snd t)} {v} raw
          w = rebuild t v r
          rest = go (next w) (rec (next w) (certificate w))
      in matched (MatchedResult.target rest) (fire r w (MatchedResult.trace rest)) (MatchedResult.raw-normal rest)
