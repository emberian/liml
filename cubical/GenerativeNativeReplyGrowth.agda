{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeReplyGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; _∙ₑ_; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×; isPropΠ; isPropΣ)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Unit.Properties using (isPropUnit*)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr)
open import Cubical.Relation.Nullary using (Dec)
import FiberGrowth
import PaidCoordinateGrowth
import GenerativeNativeCut as Native
import GenerativeGroundStore as Store
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as Owner
import GenerativeTelescope as G
import GenerativeRequestSource as S

module At (E : Native.Fact → Type) (home : Bool) {Γ} {T : G.Tel Γ}
  (g : Q.Ground Γ) (req : S.Request T) (ρ : Store.D.Env Γ)
  (remote : Bool) (send pull : ℕ → ℕ) where
  private
    module C = Native.Cut E home using (src; Paid; module At)
    module R = C.At g req ρ remote send pull using (dst; key; pushed; back; dest; out; Issue; Need; Full; finish)
    module Cache = PaidCoordinateGrowth.Cache Native.Fact
      (discreteΣ discreteℕ (λ _ → discreteΣ discreteℕ (λ _ → discreteℕ))) E
    slots = Store.store (Owner.lower-layout g T) ρ

  remote-fact lexical-fact : ℕ → Native.Fact
  remote-fact a = R.dst , R.key , a
  lexical-fact a = C.src , R.key , R.back a

  private
    scope-cache : (xs : List Store.Slot) → C.Paid xs → List Cache.Receipt
    scope-cache [] _ = []
    scope-cache (Store.name _ _ ∷ xs) paid = scope-cache xs (fst paid)
    scope-cache (Store.ticket _ k t ∷ xs) paid = ((C.src , k , t) , snd paid) ∷ scope-cache xs (fst paid)

    scope-prop : ((f : Native.Fact) → isProp (E f)) → (xs : List Store.Slot) → isProp (C.Paid xs)
    scope-prop h [] = isPropUnit*
    scope-prop h (Store.name _ _ ∷ xs) = isProp× (scope-prop h xs) isPropUnit*
    scope-prop h (Store.ticket _ k t ∷ xs) = isProp× (scope-prop h xs) (h _)

  -- All permissions, including the captured telescope, are current.
  -- The common verified issue is shared by every branch at this cut.
  module Open (issue : R.Issue) {o n b} {Old : Type o} {New : Type n} {Boundary : Type b}
    (l : Boundary → Old) (r : Boundary → New) (reply : Pushout l r → ℕ) where
    module P = Cache.Cover l r (λ x → remote-fact (reply x)) (λ x → lexical-fact (reply x))
    open P using (Saved; Section; Residual; restrict; extend; growth-obligations; module Await) public

    -- This runs the actual, typed continuation on its independently
    -- returning ticket. Its output lookup is paid by the source derivation.
    resume : (s : Saved) → Residual s → (x : Pushout l r) → R.Full (reply x)
    resume s patch x = R.finish (reply x) (issue , extend s patch x)

    -- Once a particular witness has been furnished, a predicate can
    -- inspect that very proof, the independent answer, and the computed
    -- output warrant. Its extension must follow the same chosen seams.
    module Predicate {p} (s : Saved) (patch : Residual s)
      (test : (a : ℕ) → R.Full a → Type p) where
      module Proof = FiberGrowth.Growth l r (λ x → test (reply x) (resume s patch x))
      survives : (old : Proof.Saved) → fiber Proof.restrict old ≃ Proof.Residual old
      survives = Proof.growth-obligations

    alias-old : (s : Saved) (x : Old) (y : New) →
      reply (inl x) ≡ reply (inr y) → P.Due (inr y)
    alias-old s x y same = subst (λ a → E (remote-fact a) × E (lexical-fact a)) same (s x)

    -- Co-location can even make the remote check and the lexical check
    -- identical for a previously unseen reply.
    one-grant : (y : New) → remote-fact (reply (inr y)) ≡ lexical-fact (reply (inr y)) →
      E (remote-fact (reply (inr y))) → P.Due (inr y)
    one-grant y same paid = paid , subst E same paid

    module Table (mere : (f : Native.Fact) → isProp (E f)) (saved : Saved) (checked : List Old) where
      private
        old-replies : List Old → List Cache.Receipt
        old-replies [] = []
        old-replies (x ∷ xs) = (remote-fact a , fst (saved x)) ∷ (lexical-fact a , snd (saved x)) ∷ old-replies xs
          where a = reply (inl x)

      -- These are proofs recovered at THIS cut. An arriving key/value
      -- can coincide with the moved permit, a lexical grant, or a
      -- previously covered return. The two legs may also coincide.
      receipts : List Cache.Receipt
      receipts = (remote-fact R.pushed , snd issue) ∷ (scope-cache slots (fst issue) ++ old-replies checked)

      private module D = P.Membership mere receipts
      open D using (Hit; Missing) public

      minimal : fiber restrict saved ≃ Missing
      minimal = D.unpaid saved

      -- For Boolean tables this classifies the entire native worker check,
      -- including the callback's final destination and its explicit grant.
      private
        full-prop : (a : ℕ) → isProp (R.Full a)
        full-prop a = isProp× (isProp× (isProp× (scope-prop mere slots) (mere _))
                         (isProp× (mere _) (mere _))) (mere _)

      module Full = FiberGrowth.Growth l r (λ x → R.Full (reply x))
      saved-full : Full.Saved
      saved-full x = R.finish (reply (inl x)) (issue , saved x)

      private
        agree : (x : Full.Section) → Full.restrict x ≡ saved-full
        agree x = funExt λ y → full-prop _ (x (inl y)) (saved-full y)

        reconstruct : Missing → fiber Full.restrict saved-full
        reconstruct m = run , agree run
          where
          run = resume saved (invEq (D.charges saved) m)

        charge : fiber Full.restrict saved-full → Missing
        charge (run , _) = fst minimal (sec , funExt λ y → due-prop _ (sec (inl y)) (saved y))
          where
          sec : Section
          sec x = snd (fst (run x))
          due-prop : (x : Pushout l r) → isProp (P.Due x)
          due-prop x = isProp× (mere _) (mere _)

      all-resumptions : fiber Full.restrict saved-full ≃ Missing
      all-resumptions = propBiimpl→Equiv
        (isPropΣ (isPropΠ λ x → full-prop _) (λ x → isProp→isSet (isPropΠ λ y → full-prop _) _ _))
        (isPropΠ λ f → isPropΠ λ _ → isPropΠ λ _ → mere f) charge reconstruct

      denied : (f : Native.Fact) → Hit f → (E f → ⊥) →
        fiber Full.restrict saved-full → ⊥
      denied f hit refuse solution = refuse (fst all-resumptions solution f hit (Cache.absent receipts f refuse))

      module AllOld (decide : (f : Native.Fact) → Dec (E f)) where
        private module A = D.AllOld saved decide
        open A using (Before; before-paid; Independent) public
        full : fiber Full.restrict saved-full ≃ Independent
        full = all-resumptions ∙ₑ A.difference
