{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeReflectedReceiptHole where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Path using (PathP≃Path; PathP≡doubleCompPathˡ)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma.Properties using (ΣPath≃PathΣ)
import GenerativeReflectedRequest as Code
import GenerativeReflectedWorlds as Worlds
import ReflectedCalculus

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  private module C = Code.For Atom Edge using (Request)
  module R = ReflectedCalculus.Syntax Atom Edge
  module At {Ω : R.Con} (f : C.Request Ω) where
    private module F = C.Request f using (key; warrant)
    inbox = Ω R.▻ R.reply F.key
    prior : R.Tm inbox (R.pull (R.reply F.key) R.drop)
    prior = R.inst F.warrant (R.drop {a = R.reply F.key})
    required : R.Ty inbox
    required = R.idT (R.pull (R.reply F.key) R.drop) prior R.var
    armed = inbox R.▻ required

    -- The resident body can depend on the specific payment. The vat
    -- supplies it at the cut it actually has, using an explicit map.
    module Run (answer : R.Ty armed) (body : R.Tm armed answer) where
      resident : ∀ {Ξ} → R.Tm Ξ (R.codeT armed answer)
      resident = R.box armed body

      reopen : ∀ {Ψ} (σ : R.Sub Ψ inbox) (p : R.Tm Ψ (R.pull required σ)) →
        R.Tm Ψ (R.pull answer (R.extend-sub σ p))
      reopen σ p = R.splice resident (R.extend-sub σ p)

      reduces : ∀ {Ψ} (σ : R.Sub Ψ inbox) (p : R.Tm Ψ (R.pull required σ)) →
        reopen σ p ≡ R.inst body (R.extend-sub σ p)
      reduces σ p = R.beta-splice body (R.extend-sub σ p)

module Model {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Answers : K → Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module C = Code.For Atom Edge using (Request)
  private module F = For Atom Edge using (module At; module R)
  private module W = Worlds.Model Atom Edge K Ticket Answers policy point edge using (module M; Receipt)
  module At {Ω : F.R.Con} (d : C.Request Ω) where
    private module D = C.Request d using (key; warrant)
    private module H = F.At d using (required; inbox; armed; module Run)

    -- This equivalence gives the exact additional obligation when the
    -- selected raw ticket agrees but its displayed proof has changed.
    payment : (γ : W.M.Env Ω) (u : W.Receipt (W.M.val-key D.key γ)) →
      (Σ[ e ∈ (fst (W.M.val D.warrant γ) ≡ fst u) ]
        PathP (λ i → Answers (W.M.val-key D.key γ) (e i)) (snd (W.M.val D.warrant γ)) (snd u)) ≃
      W.M.El H.required (γ , u)
    payment γ u = ΣPath≃PathΣ

    -- Changing worlds along an arbitrary path moves the evidence hole
    -- together with the stored warrant and the arriving evidenced value.
    clock : ∀ {s t : W.M.Env H.inbox} (c : s ≡ t) → W.M.El H.required s ≃ W.M.El H.required t
    clock c = pathToEquiv (cong (W.M.El H.required) c)


    successive : ∀ {s t u : W.M.Env H.inbox} (c : s ≡ t) (b : t ≡ u) (p : W.M.El H.required s) →
      fst (clock (c ∙ b)) p ≡ fst (clock b) (fst (clock c) p)
    successive c b p = substComposite (W.M.El H.required) c b p

    accepts : ∀ {s t : W.M.Env H.inbox} (c : s ≡ t) (old : W.M.El H.required s) (now : W.M.El H.required t) →
      PathP (λ i → W.M.El H.required (c i)) old now ≃ (fst (clock c) old ≡ now)
    accepts c old now = PathP≃Path (λ i → W.M.El H.required (c i)) old now

    result : (b : F.R.Ty H.armed) (t : F.R.Tm H.armed b) {Ψ : F.R.Con} (σ : F.R.Sub Ψ H.inbox)
      (p : F.R.Tm Ψ (F.R.pull H.required σ)) (δ : W.M.Env Ψ) →
      W.M.val (H.Run.reopen b t σ p) δ ≡ W.M.val t (W.M.env σ δ , W.M.val p δ)
    result b t σ p δ = refl


-- A constant receipt family isolates the independently moving endpoints.
-- The reference can still vary with the captured environment, and the
-- arriving warrant can wind independently over the very same key.
module Constant {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (K Ticket : Type m)
  (Pay : Ticket → Type m) (policy : K → K → K) (point : Atom → K)
  (edge : ∀ a b → Edge a b → point a ≡ point b) where
  private module C = Code.For Atom Edge using (Request)
  private module F = For Atom Edge using (module At; module R)
  private module W = Worlds.Model Atom Edge K Ticket (λ _ → Pay) policy point edge using (module M)
  private module Theory = Model Atom Edge K Ticket (λ _ → Pay) policy point edge using (module At)
  module At {Ω : F.R.Con} (d : C.Request Ω) where
    private module D = C.Request d using (warrant)
    private module H = F.At d using (required; inbox)
    private module T = Theory.At d using (clock)
    saved : W.M.Env H.inbox → Σ Ticket Pay
    saved γ = W.M.val D.warrant (fst γ)
    arriving : W.M.Env H.inbox → Σ Ticket Pay
    arriving = snd

    action : {s t : W.M.Env H.inbox} (c : s ≡ t) (p : W.M.El H.required s) →
      fst (T.clock c) p ≡ (sym (cong saved c) ∙∙ p ∙∙ cong arriving c)
    action c p = fromPathP {A = λ i → W.M.El H.required (c i)} (doubleCompPath-filler (sym (cong saved c)) p (cong arriving c))

    compatible : {s t : W.M.Env H.inbox} (c : s ≡ t) (p : W.M.El H.required s) (q : W.M.El H.required t) →
      PathP (λ i → W.M.El H.required (c i)) p q ≃ ((sym (cong saved c) ∙∙ p ∙∙ cong arriving c) ≡ q)
    compatible c p q = pathToEquiv (PathP≡doubleCompPathˡ (cong saved c) p q (cong arriving c))
