{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeCut where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Bool using (Bool; false; true; _and_; _or_; isSetBool)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*)
open import Agda.Builtin.Nat using (_==_)
import OpenImageSyntax as Wire
import PureLambdaSyntax as L
import GenerativeWarrants
import GenerativeCutRealization
import GenerativeRequestSource as S
import GenerativeTelescope as G
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store

-- Numeric triples are the transport worker's vocabulary at its finite cut.
-- The main construction also works for a cut returning proof objects.
Fact = ℕ × ℕ × ℕ

has : List Fact → Fact → Bool
has [] x = false
has ((p , k , t) ∷ rest) f@(p′ , k′ , t′) =
  ((p == p′) and (k == k′) and (t == t′)) or has rest f

In : List Fact → Fact → Type
In table f = has table f ≡ true

module Cut (E : Fact → Type) (home : Bool) where
  src = Wire.bit home
  module W = GenerativeWarrants.Model ℕ ℕ (λ k t → E (src , k , t))
  module C = GenerativeCutRealization.Model ℕ ℕ (λ k t → E (src , k , t))
  module V = Q.Model ℕ ℕ

  -- EVERY (gf_paid fs src) on the native store. Each occurrence has
  -- its own evidence, even when several slots carry identical numbers.
  Paid : List Store.Slot → Type
  Paid [] = Unit*
  Paid (Store.name _ _ ∷ xs) = Paid xs × Unit*
  Paid (Store.ticket id k t ∷ xs) = Paid xs × E (src , k , t)

  layout-due : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) (ρ : W.D.Env Γ) →
    C.Due T ρ ≡ Paid (Store.store (O.lower-layout g T) ρ)
  layout-due Q.emptyG G.root ρ = refl
  layout-due (Q.keyG g) (G.snoc t G.name) ρ i = layout-due g t (Store.prefix ρ) i × Unit*
  layout-due (Q.ticketG g) (G.snoc t (G.reply k)) ρ i =
    layout-due g t (Store.prefix ρ) i × E (src , V.key-read g k (Store.prefix ρ) i , ρ L.vz)

  -- This is an equivalence between actual types of evidence. The numeric
  -- model's addresses can alias, and E need not be a proposition.
  paid-cut : ∀ {Γ} (g : Q.Ground Γ) (T : G.Tel Γ) (ρ : W.D.Env Γ) →
    W.WEnv T ρ ≃ Paid (Store.store (O.lower-layout g T) ρ)
  paid-cut g T ρ = C.dictionary T ρ ∙ₑ pathToEquiv (layout-due g T ρ)

  module At {Γ} {T : G.Tel Γ} (g : Q.Ground Γ) (req : S.Request T)
    (ρ : W.D.Env Γ) (remote : Bool) (send pull : ℕ → ℕ) where
    private
      module F = S.Request req
      module Slots = Q.Slots (Q.lower g req)
      module A = V.SourceAt g req ρ
    dst = Wire.bit remote
    key = ρ Slots.key
    sent = ρ Slots.permit
    pushed = send sent
    back = pull
    dest out : ℕ → ℕ
    dest a = W.D.extend ρ (back a) Slots.destination
    out a = W.D.extend ρ (back a) Slots.callback
    Old = Paid (Store.store (O.lower-layout g T) ρ)

    -- The checker may retain all its lookups. This last one cannot ask for
    -- fresh authority: the source continuation itself constructs the proof.
    output-warrant : (a : ℕ) → Old → E (src , key , back a) → E (src , dest a , out a)
    output-warrant a old returned = transport
      (λ i → E (src , A.destination-agrees (back a) i , A.callback-agrees (back a) i))
      (W.evalW F.callback-typed δ (W.extendW {s = T} {A = G.reply F.key} {ρ = ρ} {x = back a}
        (invEq (paid-cut g T ρ) old)
        (transport (λ i → E (src , A.key-agrees (~ i) , back a)) returned)))
      where δ = W.D.extend ρ (back a)

    Issue = Old × E (dst , key , pushed)
    Need : ℕ → Type
    Need a = Issue × E (dst , key , a) × E (src , key , back a)
    Full : ℕ → Type
    Full a = Need a × E (src , dest a , out a)

    finish : (a : ℕ) → Need a → Full a
    finish a n = n , output-warrant a (fst (fst n)) (snd (snd n))

    -- For proof-valued services distinct supplied output witnesses may
    -- remain distinguishable. At a Boolean fact table there is a genuine
    -- equivalence with the reduced obligation, with an explicit inverse.
    exact : ((f : Fact) → isProp (E f)) → (a : ℕ) → Full a ≃ Need a
    exact prop a = isoToEquiv (iso fst (finish a) (λ n → refl)
      (λ f i → fst f , prop _ (snd (finish a (fst f))) (snd f) i))

table-prop : (table : List Fact) (f : Fact) → isProp (In table f)
table-prop table f = isSetBool _ _
