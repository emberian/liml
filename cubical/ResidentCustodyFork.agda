{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCustodyFork where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; idEquiv; secEq; _∙ₑ_; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-contractFst; Σ-cong-equiv-snd; ≃-×)
open import Cubical.Data.Nat.Base using (ℕ)
import ResidentProtocol as RP
import ResidentCustody as C
import ConversionFrameArchive as Archive

-- Issuing two local receipts for a shared grant can lose their common
-- origin, even when both dependents keep all of their future dialogues.
module Joint {u a b l r} {U : Type u} {A : Type a} {B : Type b}
    (left : U → A) (right : U → B) (L : A → Type l) (R : B → Type r) where
  pair : U → A × B
  pair g = left g , right g
  Future : A × B → Type _
  Future (i , j) = L i × R j

  Shared = Σ[ g ∈ U ] Future (pair g)
  Independent = Σ A L × Σ B R
  deliver : Shared → Independent
  deliver (g , l , r) = (left g , l) , (right g , r)

  -- A branch can continue under a different policy at a different cut.
  -- The remaining obligation is a common grant plus both actual paths.
  module Factor = Archive.Over pair {A = λ g → Future (pair g)} {B = Future} (λ _ → idEquiv _)

  origins : (i : Independent) → fiber deliver i ≃ fiber pair (fst (fst i) , fst (snd i))
  origins ((a , l) , (b , r)) = isoToEquiv (iso
    (λ { (u , h) → u , (λ k → (fst (fst (h k)) , fst (snd (h k))) , snd (fst (h k)) , snd (snd (h k))) })
    (λ { (u , h) → u , (λ k → (fst (fst (h k)) , fst (snd (h k))) , snd (fst (h k)) , snd (snd (h k))) })
    (λ _ → refl) (λ _ → refl)) ∙ₑ Factor.classify ((a , b) , l , r)

-- The homotopy fiber of copying, evaluated at possibly different grants.
-- Taking a propositional truncation here would erase the way they reconcile.
diagonal : ∀ {ℓ} {A : Type ℓ} (a b : A) → fiber (λ (u : A) → u , u) (a , b) ≃ (a ≡ b)
diagonal a b = isoToEquiv (iso forward back (λ _ → refl) (λ _ → refl)) ∙ₑ Σ-contractFst (isContrSingl a)
  where
  forward : _ → Σ[ p ∈ singl a ] fst p ≡ b
  forward (v , h) = (v , (λ i → fst (h (~ i)))) , (λ i → snd (h i))
  back : (Σ[ p ∈ singl a ] fst p ≡ b) → _
  back ((v , p) , q) = v , (λ i → p (~ i) , q i)

module Calls {ℓ a b c} {S : RP.Signature ℓ ℓ ℓ} (policy : C.Policy S)
    {A : RP.Signature.World S → Type a} {B : RP.Signature.World S → Type b}
    {D : RP.Signature.World S → Type c} {x}
    (p : RP.Protocol.Program S A x) (d : C.Policy.State policy x) (n : ℕ)
    (s : C.Under.C.Trace policy n p)
    (k : (y : RP.Signature.World S) → A y → RP.Protocol.Program S B y)
    (k′ : (y : RP.Signature.World S) → A y → RP.Protocol.Program S D y) where
  module W = C.Under policy
  module K = W.Capture k
  module J = W.Capture k′
  Grants = W.PrefixGrants n p d s
  L : Grants → Type _
  L gs = W.R.Play (W.watch (K.K.resume n p s) (W.remaining n p d s gs))
  R : Grants → Type _
  R gs = W.R.Play (W.watch (J.K.resume n p s) (W.remaining n p d s gs))

  module M = Joint (λ (g : Grants) → g) (λ g → g) L R
  Issued = fiber (K.photograph n p d) s × fiber (J.photograph n p d) s
  decode : Issued ≃ M.Independent
  decode = ≃-× (K.reissue n p d s) (J.reissue n p d s)

  fork : M.Shared → Issued
  fork j = invEq decode (M.deliver j)

  -- This compares the two *actual* charged client executions, opened at
  -- one ordinary photograph. The tails may ask entirely different questions.
  merge : (b : Issued) → fiber fork b ≃ (fst (fst (fst decode b)) ≡ fst (snd (fst decode b)))
  merge b = Σ-cong-equiv-snd (λ j → congEquiv decode ∙ₑ compPathlEquiv (sym (secEq decode (M.deliver j))))
    ∙ₑ M.origins (fst decode b) ∙ₑ diagonal _ _
