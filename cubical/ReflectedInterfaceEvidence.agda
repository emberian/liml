{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedInterfaceEvidence where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Equiv using (_≃_; invEq; _∙ₑ_)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import ReflectedBooleanCompletion
import ReflectedClock as Clock
import TwoPort
import ResidentPortSyntax as PortSyntax
import DependentInterfaceNormalization as Normalization
import PureLambdaNormal as L

module LiftTerms {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module C = ReflectedBooleanCompletion.Completion Atom Edge
  open C.S

  FreeTm : ∀ {Γ} → C.Completed Γ → Type ℓ
  FreeTm {Γ} c = Σ[ a ∈ Ty Γ ] Σ[ t ∈ Tm Γ a ] C.old a ≡ c

  own : ∀ {Γ a} → Tm Γ a → FreeTm (C.old a)
  own {a = a} t = a , t , refl

  module Universal {m} {Γ} (P : C.Completed Γ → Type m) where
    Old = (a : Ty Γ) → Tm Γ a → P (C.old a)
    Complete = (c : C.Completed Γ) → FreeTm c → P c

    restrict : Complete → Old
    restrict d a t = d (C.old a) (own t)

    extend : Old → Complete
    extend f c (a , t , p) = subst P p (f a t)

    free : Complete ≃ Old
    free = isoToEquiv (iso restrict extend
      (λ f → funExt λ a → funExt λ t → substRefl {B = P} (f a t))
      (λ d → funExt λ c → funExt λ { (a , t , p) →
        fromPathP (λ i → d (p i) (a , t , (λ j → p (i ∧ j)))) }))

  realize-route : ∀ {Γ} {a : Ty Γ} {c} (t : Tm Γ a) (p : C.old a ≡ c) →
    subst FreeTm p (own t) ≡ (a , t , p)
  realize-route {a = a} t p = fromPathP λ i → a , t , (λ j → p (i ∧ j))

  inst-receipt : ∀ {Γ Δ c} (σ : Sub Δ Γ) → FreeTm c → FreeTm (C.reindex σ c)
  inst-receipt σ (a , t , p) = pull a σ , inst t σ , cong (C.reindex σ) p

  Total : Con → Type ℓ
  Total Γ = Σ (C.Completed Γ) FreeTm

  change : ∀ {Γ Δ} → Sub Δ Γ → Total Γ → Total Δ
  change σ (c , u) = C.reindex σ c , inst-receipt σ u

  -- The total unit and composition paths move the type, the old term,
  -- and its route. On generators they are the old ty/tm equations.
  change-id : ∀ {Γ} (z : Total Γ) → change ident z ≡ z
  change-id (c , a , t , p) =
    J (λ c p → change ident (c , a , t , p) ≡ (c , a , t , p))
      (λ i → C.old (ty-id a i) , ty-id a i , tm-id t i , refl) p

  change-comp : ∀ {Γ Δ Θ} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (z : Total Γ) →
    change τ (change σ z) ≡ change (comp σ τ) z
  change-comp σ τ (c , a , t , p) =
    J (λ c p → change τ (change σ (c , a , t , p)) ≡ change (comp σ τ) (c , a , t , p))
      (λ i → C.old (ty-comp a σ τ i) , ty-comp a σ τ i , tm-comp t σ τ i , refl) p

  bool-receipt : ∀ {Γ Δ} (σ : Sub Δ Γ) → Bool → FreeTm (C.old (bool Δ))
  bool-receipt {Γ} σ b = pull (bool Γ) σ , inst (bit b) σ , C.bool-pull σ

  bool-carry : ∀ {Γ Δ} (σ : Sub Δ Γ) (b : Bool) →
    C.Guards.carry FreeTm σ (inst-receipt σ (own (bit b))) ≡ bool-receipt σ b
  bool-carry σ b = realize-route (inst (bit b) σ) (C.bool-pull σ)

  bool-id : ∀ {Γ} (b : Bool) → bool-receipt (ident {Γ}) b ≡ own (bit b)
  bool-id {Γ} b =
    (λ i → pull a ident , inst (bit b) ident , C.unit-cell C.here i)
    ∙ λ i → ty-id a i , tm-id (bit b) i , (λ j → C.old (ty-id a (i ∨ j)))
    where a = bool Γ

  -- The two ways of getting a bit into the same completed guard agree
  -- as actual receipts, including the path through the added square.
  bool-comp : ∀ {Γ Δ Θ} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (b : Bool) →
    (pull (pull (bool Γ) σ) τ , inst (inst (bit b) σ) τ ,
     (cong (C.reindex τ) (C.bool-pull σ) ∙ C.bool-pull τ))
      ≡ bool-receipt (comp σ τ) b
  bool-comp {Γ} σ τ b =
    (λ i → ty-comp a σ τ i , tm-comp (bit b) σ τ i ,
       (C.bool-composition σ τ i ∙ (λ j → C.bool-pull τ (i ∨ j))))
    ∙ λ i → pull a (comp σ τ) , inst (bit b) (comp σ τ) ,
       (sym (rUnit (C.bool-pull (comp σ τ))) i)
    where a = bool Γ

  module Ground {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
                (atom : Atom → X) (edge : ∀ a b → Edge a b → atom a ≡ atom b) where
    module G = C.Standard X F policy atom edge
    read : ∀ {Γ c} → FreeTm c → (δ : G.M.Env Γ) → G.interpret c δ
    read {Γ} {c} receipt δ =
      Universal.extend (λ a → G.interpret a δ) (λ _ t → G.M.val t δ) c receipt

    read-bit : ∀ {Γ Δ} (σ : Sub Δ Γ) (b : Bool) (δ : G.M.Env Δ) →
      read (bool-receipt σ b) δ ≡ lift b
    read-bit σ b δ = G.ground-carry σ δ (lift b)

  -- The arity-level program computes a completed type. Its displayed
  -- evidence is an old indexed term together with its route to that type.
  module Interface (Γ : Con) where
    module N = Normalization.Model (C.Completed Γ) (Unit* {ℓ})
    module I = N.I

    module Over {Δ : L.Ctx} (Ω : I.Context Δ) where
      P : I.Family Ω L.key
      P _ = FreeTm

      module R = N.At Ω P

      module Written (code : L.Term Δ L.key) where
        Cut = I.World Ω

        receipts : (a : Cut → Ty Γ) (t : (w : Cut) → Tm Γ (a w))
          (path : (w : Cut) → C.old (a w) ≡ N.D.eval code (I.env Ω w)) → R.Proof code
        receipts a t path w = a w , t w , path w

        normalize : R.Proof code → R.Normal
        normalize h = R.normalize (code , h)

        paths : (h k : R.Proof code) → (h ≡ k) ≃ (normalize h ≡ normalize k)
        paths = R.same-source-path code

    -- A completed type received as an input can pass through an actual
    -- beta redex while the associated old term and its route stay available.
    module Saved (c : C.Completed Γ) where
      Δ = L.∅ L.▻ L.key

      empty-env : N.D.Env L.∅
      empty-env ()

      Ω : I.Context Δ
      Ω = I.context (Unit* {ℓ}) (λ _ → N.D.extend empty-env c)

      code : L.Term Δ L.key
      code = L.app (L.lam (L.var L.vz)) (L.var L.vz)

      module W = Over.Written Ω code

      keep : FreeTm c → Over.R.Normal Ω
      keep u = W.normalize (λ _ → u)

      receipt-paths : (u v : FreeTm c) → (u ≡ v) ≃ (keep u ≡ keep v)
      receipt-paths u v = isoToEquiv (iso (λ p i _ → p i) (λ p i → p i tt*)
        (λ p → refl) (λ p → refl)) ∙ₑ W.paths (λ _ → u) (λ _ → v)

  -- A guard can cross the genuinely new Boolean weakening edge. Reading
  -- its normal interface receipt still recovers the bit in any standard
  -- ground with an environment at this cut.
  module Guards {Γ Δ} (σ : Sub Δ Γ) where
    module At = Interface.Saved Δ (C.old (bool Δ))

    guard : Bool → Interface.Over.R.Normal Δ At.Ω
    guard b = At.keep (bool-receipt σ b)

    module Test {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
                (atom : Atom → X) (edge : ∀ a b → Edge a b → atom a ≡ atom b) where
      module Reader = Ground X F policy atom edge

      recover : (δ : Reader.G.M.Env Δ) → guard false ≡ guard true → ⊥
      recover δ h = false≢true
        (sym (cong lower (Reader.read-bit σ false δ))
        ∙ cong (λ r → lower (Reader.read r δ)) (invEq (At.receipt-paths _ _) h)
        ∙ cong lower (Reader.read-bit σ true δ))

-- Hold the original indexed term fixed. Only the path stored in its
-- receipt changes. The clock model of the reflected syntax observes the
-- two paths in the very same completed type.
module ClockReceipt where
  module K = LiftTerms Unit (λ _ _ → Unit)
  open K.C.S
  module G = K.Ground TwoPort.TwoPort Clock.Slots (λ _ q → q) (λ _ → TwoPort.standard)
                      (λ _ _ _ → TwoPort.swap)

  Γ = Clock.slot Clock.clock
  a : Ty Γ
  a = pull (reply Clock.clock) (drop {a = reply Clock.clock})

  c = K.C.old a
  module Saved = K.Interface.Saved Γ c

  line : c ≡ c
  line = cong (λ q → K.C.old (pull (reply q) (drop {a = reply Clock.clock})))
              (Clock.turn {empty})

  still moved : K.FreeTm c
  still = a , var , refl
  moved = a , var , line

  env₀ : G.G.M.Env Γ
  env₀ = tt* , lift false

  read : K.FreeTm c → Bool
  read u = lower (G.read u env₀)

  still-reads : read still ≡ false
  still-reads = cong lower (transportRefl (lift {j = ℓ-suc ℓ-zero} false))

  moved-reads : read moved ≡ true
  moved-reads = PortSyntax.lower-subst {j = ℓ-suc ℓ-zero} TwoPort.Address TwoPort.swap false
              ∙ TwoPort.port₀

  normalized-routes-differ : Saved.keep still ≡ Saved.keep moved → ⊥
  normalized-routes-differ p = false≢true
    (sym still-reads ∙ cong read (invEq (Saved.receipt-paths still moved) p) ∙ moved-reads)
