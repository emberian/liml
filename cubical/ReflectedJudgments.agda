{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedJudgments where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import ReflectedCalculus
import ResidentLanguage

module Tower {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module L = ReflectedCalculus.Syntax Atom Edge

  -- A ground signature for the NEXT instance of the calculus. The indices
  -- of a judgment are actual expressions of the lower quotient syntax.
  mutual
    data Judgment : Type ℓ where
      contexts : Judgment
      types keys : L.Con → Judgment
      subs : L.Con → L.Con → Judgment
      terms : (Γ : L.Con) → L.Ty Γ → Judgment
      commands : (Γ : L.Con) → L.Key Γ → L.Ty (L.names Γ) → Judgment
      both : Judgment → Judgment
      conversion : (j : Judgment) → Read j → Read j → Judgment

    Read : Judgment → Type ℓ
    Read contexts = L.Con
    Read (types Γ) = L.Ty Γ
    Read (keys Γ) = L.Key Γ
    Read (subs Δ Γ) = L.Sub Δ Γ
    Read (terms Γ a) = L.Tm Γ a
    Read (commands Γ x a) = L.Cmd Γ x a
    Read (both j) = Read j × Read j
    Read (conversion j u v) = u ≡ v

  module Upper = ReflectedCalculus.Syntax Judgment _≡_
  module U = Upper.Model Judgment Read (λ x _ → x) (λ j → j) (λ _ _ e → e)

  quoted : Judgment → Upper.Ty Upper.empty
  quoted j = Upper.reply (Upper.atom j)

  decode-quoted : (j : Judgment) → U.El (quoted j) tt* ≡ Read j
  decode-quoted j = refl

  -- The upper grammar's generated key paths reindex inhabitants of lower
  -- judgments, even when the index path is itself a lower rule.
  quote-eq : ∀ {j k} (p : j ≡ k) → quoted j ≡ quoted k
  quote-eq {j} {k} p = cong Upper.reply (Upper.equate j k p)

  retype : ∀ {Γ a b} (p : a ≡ b) (t : L.Tm Γ a) →
    subst (λ a → U.El a tt*) (quote-eq (cong (terms Γ) p)) t ≡ subst (L.Tm Γ) p t
  retype p t = refl

  -- The upper resident reads an actual judgment, computes the next request
  -- from its inhabitant, and uses that inhabitant as the next warrant.
  -- Its source is polymorphic in the resolver installed in the telescope.
  module M = ResidentLanguage.Machine Judgment Read (λ x _ → x)

  Resolver = (j : Judgment) → Read j → Judgment
  resolverTy : ∀ {G} → M.Ty G (λ _ → Resolver)
  resolverTy = M.piT M.name (M.piT (M.evidence M.top) M.name)

  ask : (n : ℕ) {G : Type ℓ} {Γ : M.Con G} {x q : G → Judgment}
        {w : (g : G) → Read (x g)} {f : G → Resolver} →
        M.Tm G (λ g → Read (x g)) w → M.Tm G (λ _ → Judgment) q →
        M.Tm G (λ _ → Resolver) f → M.Body Γ x Read
  ask zero w q f = M.demand q w (M.inst q M.wk) (M.finish M.top)
  ask (suc n) w q f = M.demand q w (M.inst q M.wk)
    (ask n M.top (M.app (M.app (M.inst f M.wk) (M.inst q M.wk)) M.top) (M.inst f M.wk))

  Catalog = Unit* {ℓ} × Judgment
  Authorized = Σ Catalog (λ c → Read (snd c))
  Controls = Authorized × Resolver

  bindings : M.Con Controls
  bindings = M.extend (M.extend (M.extend M.empty M.name) (M.evidence M.top)) resolverTy

  begin : Controls → Judgment
  begin g = snd (fst (fst g))

  atBegin : M.Tm Controls (λ _ → Judgment) begin
  atBegin = M.inst (M.inst M.top M.wk) M.wk

  program : ℕ → M.Body bindings begin Read
  program n = ask n (M.inst M.top M.wk) atBegin M.top

  archive : ℕ → M.Image bindings Read
  archive n = M.archive begin atBegin (M.evidence M.top) (program n)

  lookup-type : Resolver
  lookup-type contexts Γ = types Γ
  lookup-type (types Γ) a = terms Γ a
  lookup-type j _ = j

  compare-terms : Resolver
  compare-terms contexts Γ = types Γ
  compare-terms (types Γ) a = both (terms Γ a)
  compare-terms (both j) (u , v) = conversion j u v
  compare-terms j _ = j

  install : Resolver → Controls
  install resolve = ((tt* , contexts) , L.empty) , resolve

  -- A run of the installed three-read program is precisely an open term,
  -- together with the context and type that make it a legal answer.
  TermPackage = Σ[ Γ ∈ L.Con ] Σ[ a ∈ L.Ty Γ ] L.Tm Γ a

  terms-read : M.Run (program 2) (install lookup-type) ≃ TermPackage
  terms-read = isoToEquiv (iso
    (λ { (Γ , a , t , _) → Γ , a , t })
    (λ { (Γ , a , t) → Γ , a , t , tt* })
    (λ _ → refl) (λ { (Γ , a , t , tt*) → refl }))

  typed-return : (Γ : L.Con) (a : L.Ty Γ) (t : L.Tm Γ a) →
    M.result (program 2) (install lookup-type) (Γ , a , t , tt*) ≡ t
  typed-return Γ a t = refl

  -- This image has no local conversion oracle. The fourth request asks
  -- for a path between the two terms supplied by the third response.
  CheckPackage = Σ[ Γ ∈ L.Con ] Σ[ a ∈ L.Ty Γ ]
                 Σ[ pair ∈ (L.Tm Γ a × L.Tm Γ a) ] fst pair ≡ snd pair

  comparisons-read : M.Run (program 3) (install compare-terms) ≃ CheckPackage
  comparisons-read = isoToEquiv (iso
    (λ { (Γ , a , pair , p , _) → Γ , a , pair , p })
    (λ { (Γ , a , pair , p) → Γ , a , pair , p , tt* })
    (λ _ → refl) (λ { (Γ , a , pair , p , tt*) → refl }))

  returned-proof : (Γ : L.Con) (a : L.Ty Γ) (s t : L.Tm Γ a) (p : s ≡ t) →
    M.result (program 3) (install compare-terms) (Γ , a , (s , t) , p , tt*) ≡ p
  returned-proof Γ a s t p = refl

  -- A generated beta rule really is a legal service response.
  computes-beta : ∀ {Γ a b} (k : L.Tm (Γ L.▻ a) b) (u : L.Tm Γ a) →
    M.result (program 3) (install compare-terms)
      (Γ , L.pull b (L.single u) , (L.app (L.lam k) u , L.inst k (L.single u)) ,
       L.beta k u , tt*) ≡ L.beta k u
  computes-beta k u = refl

-- Stratification is an index on the presentations themselves. Even though
-- all their small sorts live at ℓ, decoding at successor n refers only to
-- the preceding grammar. Any finite number of reflection stages is allowed.
record Presentation (ℓ : Level) : Type (ℓ-suc ℓ) where
  constructor presentation
  field
    alphabet : Type ℓ
    paths : alphabet → alphabet → Type ℓ

module Stages {ℓ} (seed : Presentation ℓ) where
  open Presentation

  next : Presentation ℓ → Presentation ℓ
  next (presentation a e) = presentation (Tower.Judgment a e) _≡_

  stage : ℕ → Presentation ℓ
  stage zero = seed
  stage (suc n) = next (stage n)

  module At (n : ℕ) where
    module R = Tower (alphabet (stage n)) (paths (stage n))
    module Successor = ReflectedCalculus.Syntax (alphabet (stage (suc n))) (paths (stage (suc n)))

    classify : R.Judgment → Successor.Ty Successor.empty
    classify = R.quoted

    -- Every stage supplies its successor with a proof-reading resident.
    -- The statement, both its endpoints, and the returned path all refer
    -- to the generated expressions of the preceding stage.
    read-proof = R.returned-proof
