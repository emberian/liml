{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWarrantObservation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeWarrants
import GenerativeRequestMeaning
import TwoPort as Ports

-- Every authored computation returns a raw value paired with its
-- specific warrant. Changing the paid environment may change that
-- warrant even when every erased higher-order variable is fixed.
module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module B = W.B
  module D = W.D

  module At {Γ a} {s : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} (d : G.Has s A t) where
    evaluate : (ρ : D.Env Γ) → W.WEnv s ρ → Σ (D.Val a) (B.El A ρ)
    evaluate ρ η = D.eval t ρ , W.evalW d ρ η

    raw-path : {ρ δ : D.Env Γ} (p : Path (D.Env Γ) ρ δ) (η : W.WEnv s ρ) (ν : W.WEnv s δ) →
      fst (evaluate ρ η) ≡ fst (evaluate δ ν)
    raw-path p η ν = cong (D.eval t) p

  -- Quantifying observations at every arity makes this separation exact:
  -- the source variables form a jointly complete family of raw tests.
  -- At higher types the separate test paths need not form the uniquely
  -- determined natural comparison; the implications retain that distinction.
  RawAgreement : ∀ {Γ} (s : G.Tel Γ) → D.Env Γ → D.Env Γ → Type ℓ
  RawAgreement {Γ} s ρ δ = ∀ {a} {A : G.Ty Γ a} {t : L.Term Γ a} →
    G.Has s A t → D.eval t ρ ≡ D.eval t δ

  agreement : ∀ {Γ} (s : G.Tel Γ) {ρ δ : D.Env Γ} → Path (D.Env Γ) ρ δ → RawAgreement s ρ δ
  agreement s p {t = t} _ = cong (D.eval t) p

  all-tests : ∀ {Γ} (s : G.Tel Γ) {ρ δ : D.Env Γ} → RawAgreement s ρ δ → Path (D.Env Γ) ρ δ
  all-tests s agree i v = agree (G.var v) i

-- The normalization clock may move during the archived call. At *any*
-- position the authored destination factors through the raw arriving token,
-- even when there are distinct inhabitants of that token's warrant type.
module Request {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) (F : K → Type ℓ)
    (receipt : (k : K) → (Σ T (Answers k)) ≃ F k) where
  module M = GenerativeRequestMeaning.Model K T Answers F receipt
  module At {Γ} (s : G.Tel Γ) (x : K) (A : K → Type ℓ) (k : (z : K) → F z → M.P.Program A z)
            (o : M.At.Origin s x A k) where
    module Run = M.At.SourceAt s x A k o
    same-destination : (i : I) (u v : F (Run.key-path i)) →
      fst (Run.unpack i u) ≡ fst (Run.unpack i v) → Run.stop i u ≡ Run.stop i v
    same-destination i u v = cong (λ t → Run.loc t i)

-- A single raw ticket has two distinguishable warrants. The returning
-- variable preserves exactly the chosen one. No authored raw key program
-- can compute that bit, even though the constant family admits such a
-- pointwise Boolean observer at every cut.
module Bit where
  module M = Model Bool Unit (λ _ _ → Bool)
  open M
  Γ = L.∅ L.▻ L.key L.▻ L.ticket
  keys = G.snoc G.root G.name
  s = G.snoc keys (G.reply (L.var L.vz))

  ρ : D.Env Γ
  ρ = D.extend (D.extend (B.I.env (B.worlds G.root) tt*) false) tt

  pay : Bool → W.WEnv s ρ
  pay b L.vz = b
  pay b (L.vs L.vz) = tt*
  pay b (L.vs (L.vs ()))

  token : G.Has s (G.lookup s L.vz) (L.var L.vz)
  token = G.var L.vz

  retains-bit : (b : Bool) → snd (At.evaluate token ρ (pay b)) ≡ b
  retains-bit _ = refl

  disjoint : At.evaluate token ρ (pay false) ≡ At.evaluate token ρ (pay true) → ⊥
  disjoint h = false≢true (cong snd h)

  no-route : (t : L.Term Γ L.key) (d : G.Has s G.name t) →
    ((b : Bool) → fst (At.evaluate d ρ (pay b)) ≡ b) → ⊥
  no-route t d reads = false≢true
    (sym (reads false) ∙ At.raw-path d refl (pay false) (pay true) ∙ reads true)

-- A second obstruction is geometric. Even an arbitrary dependent
-- function on all two-port interfaces must identify swapped addresses
-- when its result type stays fixed. Keeping a moving result family
-- allows an observation to distinguish these concrete addresses.
module Monodromy where
  collapse : ∀ {ℓ} {Y : Type ℓ} (observe : (p : Ports.TwoPort) → Ports.Address p → Y) →
    observe Ports.standard false ≡ observe Ports.standard true
  collapse observe i = observe (Ports.swap i) (subst-filler Ports.Address Ports.swap false i)

  no-label : (observe : (p : Ports.TwoPort) → Ports.Address p → Bool) →
    ((b : Bool) → observe Ports.standard b ≡ b) → ⊥
  no-label observe labels = false≢true (sym (labels false) ∙ collapse observe ∙ labels true)

  respond = Ports.respond

  distinguishes : fst (respond Ports.standard false) ≡ fst (respond Ports.standard true) → ⊥
  distinguishes p with respond Ports.standard false | respond Ports.standard true
  ... | false , apart | _ = apart refl
  ... | true , _ | true , apart = apart refl
  ... | true , _ | false , _ = false≢true (sym p)
