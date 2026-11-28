{-# OPTIONS --cubical --safe --guardedness #-}
module EffectFiniteCut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; isEquiv)
open import Cubical.Data.Empty.Base as E using (⊥; ⊥*)
import Cubical.Data.SumFin.Base as F
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order.Recursive using (module Minimal)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as T
import EffectFiniteObservation as O
import ResidentProtocol as RP

-- A provider can expose universal search for its reply type. Data for an
-- enumerated finite protocol provides one implementation, including when
-- its particular reply set is empty; no common cardinality is required.
Search : ∀ {r} → Type r → Type (ℓ-suc r)
Search {r} X = (P : X → Type r) → ((x : X) → Dec (P x)) → Dec ((x : X) → P x)

private
  finite : ∀ {r n} (P : F.Fin n → Type r) →
           ((x : F.Fin n) → Dec (P x)) → Dec ((x : F.Fin n) → P x)
  finite {n = zero} P test = yes (λ ())
  finite {n = suc n} P test with test F.fzero | finite {n = n} (λ i → P (F.fsuc i)) (λ i → test (F.fsuc i))
  ... | no missing | _ = no (λ all → missing (all F.fzero))
  ... | yes head | no missing = no (λ all → missing (λ i → all (F.fsuc i)))
  ... | yes head | yes tail = yes λ { F.fzero → head ; (F.fsuc i) → tail i }

enumerated : ∀ {r} {X : Type r} {n} → X ≃ F.Fin n → Search X
enumerated {n = n} e P test with finite {n = n} (λ i → P (invEq e i)) (λ i → test (invEq e i))
... | no missing = no (λ all → missing (λ i → all (invEq e i)))
... | yes all = yes (λ x → subst P (retEq e x) (all (e .fst x)))

module For {w c r a} (S : RP.Signature w c r) (A : RP.Signature.World S → Type a)
           (search : (x : RP.Signature.World S) (o : RP.Signature.Command S x) →
             Search (RP.Signature.Answer S x o)) where
  module P = O.For S A

  test : ∀ n {x} (f : P.Prefix n x) → Dec (P.Total n f)
  test zero f = no lower
  test (suc n) (inl z) = yes tt*
  test (suc n) {x} (inr (o , k)) = search x o (λ v → P.Total n (k v)) (λ v → test n (k v))

  -- A merely existing bound gives an actual least one. Its fiber is a
  -- proposition, which permits this use of propositional truncation
  -- without choice or excluded middle over programs.
  modulus : ∀ {x} (p : P.Body x) → T.∥ Σ[ n ∈ ℕ ] P.Bounds n p ∥₁ →
            Σ[ n ∈ ℕ ] Minimal.Least (λ i → P.Bounds i p) n
  modulus p = T.rec (Minimal.isPropΣLeast (λ n → P.total-prop n (P.observe n p)))
                    (Minimal.→Least (λ n → test n (P.observe n p)))

module Generated {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module L = O.Source Atom Edge m

  module At (K : L.O.Ground m) (search : (x : L.O.Ground.World K) → Search (L.O.Ground.Ticket K x))
            {Γ x a} (c : L.S.Cmd Γ x a) (γ : L.O.Sem.Env K Γ) where
    module M = L.O.Sem K
    module Probe = For M.signature (λ w → M.El a (γ , w)) (λ _ o → search (fst o))
    module P = Probe.P
    program = M.execute c γ

    cut : Σ[ n ∈ ℕ ] Minimal.Least (λ n → P.Bounds n program) n
    cut = Probe.modulus program (T.map (λ { (n , works) → n , works K γ }) (L.bounded c))

    -- The target may be any semantic program, including one for which
    -- no source representative is known.
    recognizes : (q : P.Body (M.val-key x γ)) →
      P.observe (fst cut) program ≡ P.observe (fst cut) q → program ≡ q
    recognizes q = P.reflects (fst cut) program q (fst (snd cut))

    comparisons : (q : P.Body (M.val-key x γ)) →
      isEquiv (cong {x = program} {y = q} (P.observe (fst cut)))
    comparisons q = P.full-at (fst cut) program q (fst (snd cut))
