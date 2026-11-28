{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGlobularInquiry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq; idEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (tt*)
import GlobularObservation as G
import ReflectedJudgments
import ReflectedGlobularTerms

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module R = ReflectedJudgments.Tower Atom Edge
    using (Judgment; Read; conversion; terms; contexts; Resolver; module L; module M; program; install)
  module H = ReflectedGlobularTerms.For Atom Edge
  module L = R.L

  -- The upper alphabet contains the statement of an arbitrary higher
  -- proof about a lower judgment. A proof returned at its address
  -- decodes to the requested cell, with every boundary kept fixed.
  module Statement (j : R.Judgment) where
    mutual
      code : (n : ℕ) → G.Boundary n (R.Read j) → R.Judgment
      code zero _ = j
      code (suc n) (b , u , v) = R.conversion (code n b) (fst (encode n b) u) (fst (encode n b) v)

      encode : (n : ℕ) (b : G.Boundary n (R.Read j)) → G.Cell n (R.Read j) b ≃ R.Read (code n b)
      encode zero _ = idEquiv _
      encode (suc n) (b , u , v) = congEquiv {x = u} {y = v} (encode n b)

  record Question (Γ : L.Con) : Type ℓ where
    field
      family : L.Ty Γ
      depth : ℕ
      rim : G.Boundary depth (L.Tm Γ family)
    Answer = G.Cell depth (L.Tm Γ family) rim
    module At = H.At Γ family
    module S = Statement (R.terms Γ family)
    wanted = S.code depth rim
    wire = S.encode depth rim
    proof-type = At.form depth rim

  -- The first remote response selects a context. Only then is the
  -- statement of the second request determined. The vat has a warrant
  -- for the first request; it does not start with the requested proof.
  module Ask (query : (Γ : L.Con) → Question Γ) where
    open Question
    resolve : R.Resolver
    resolve R.contexts Γ = wanted (query Γ)
    resolve j _ = j

    worker = R.program 1
    origin = R.install resolve
    Runs = R.M.Run worker origin
    Answers = Σ[ Γ ∈ L.Con ] Answer (query Γ)

    inspect : Runs → Answers
    inspect (Γ , answer , _) = Γ , invEq (wire (query Γ)) answer

    send : Answers → Runs
    send (Γ , h) = Γ , fst (wire (query Γ)) h , tt*

    exact : Runs ≃ Answers
    exact = isoToEquiv (iso inspect send
      (λ { (Γ , h) i → Γ , retEq (wire (query Γ)) h i })
      (λ { (Γ , h , tt*) i → Γ , secEq (wire (query Γ)) h i , tt* }))

    -- Consume the actual result of the upper resident to produce lower
    -- object-language proof code. Different responses can supply
    -- different higher proofs at exactly the same requested statement.
    consume : (r : Runs) → L.Tm (fst r) (proof-type (query (fst r)))
    consume (Γ , h , _) = At.write (query Γ) (depth (query Γ)) (rim (query Γ))
      (invEq (wire (query Γ)) (R.M.result worker origin (Γ , h , tt*)))

    module Read {m} (X : Type m) (F : X → Type m) (gate : X → X → X)
      (point : Atom → X) (path : ∀ a b → Edge a b → point a ≡ point b) where
      module M = H.Read X F gate point path
      returned : (r : Runs) (γ : M.M.Env (fst r)) →
        let Γ = fst r
            q = query Γ
        in fst (M.Cut.meaning Γ (family q) γ (depth q) (rim q)) (M.M.val (consume r) γ)
           ≡ G.act (depth q) (λ t → M.M.val t γ) (rim q) (snd (inspect r))
      returned (Γ , h , _) γ = M.Cut.exact Γ (family (query Γ)) γ
        (depth (query Γ)) (rim (query Γ)) (invEq (wire (query Γ)) h)
