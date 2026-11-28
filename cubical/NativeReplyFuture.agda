{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyFuture where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEq; invEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv; fiberProjEquiv)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Empty.Base using (rec*)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Foundations.Equiv.Base using (idEquiv)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁)
open import ReplyUniverse
import ReplyUniverseTyping as T
import ReplyUniverseGrowth as G
import NativeReplyRepresentation as Field

-- Continue at this cut with any further *formed program in the executable
-- grammar*. It may choose addresses and further commands from incoming
-- words. A clock-bearing and a bare environment may carry different proof
-- data for their live local variables.
module At {ℓ} (X : Type ℓ) (base t : X) (Admit : ℕ → ℕ → ℕ → Type ℓ) where
  module C = Field.Clocked X base Admit
  module A = G.Along {J = C.J t} {K = Admit} (λ _ _ _ → fst)

  hiding-clocks : ∀ fs (hs : A.New.All fs) → A.Local fs hs ≃ C.Clocks fs t
  hiding-clocks [] hs = idEquiv _
  hiding-clocks (fact r k n ∷ fs) (h , hs) =
    Σ-cong-equiv (invEquiv (fiberProjEquiv (Admit r k n) (λ _ → base ≡ t) h))
      (λ _ → hiding-clocks fs hs)

  More : Maybe (Cubical.Data.List.Base.List Fact) → Type ℓ
  More nothing = Unit*
  More (just fs) = C.Clocks fs t

  clocks : ∀ m (e : A.New.Can m) → A.Origins m e ≃ More m
  clocks nothing no = rec* no
  clocks (just fs) e = hiding-clocks fs e

  points : base ≡ t → ∀ fs → C.Clocks fs t
  points p [] = tt*
  points p (f ∷ fs) = p , points p fs

  inhabit : base ≡ t → ∀ m → More m
  inhabit p nothing = tt*
  inhabit p (just fs) = points p fs

  module Continue {Γ p} (d : T.Formed Γ p) (vs : Words)
      (rich : A.Old.F.C.Env Γ (registers vs)) (raw : A.New.F.C.Env Γ (registers vs)) where
    module E = A.Executions d vs rich raw
    Full = A.Old.F.M.P.Play E.old-run
    Bare = A.New.F.M.P.Play E.new-run
    forget = E.promote

    native-fields = A.New.F.M.fields E.new-run
    rich-fields = A.Old.F.M.fields E.old-run

    -- Ties the ordinary interpreter's promotion to a closed formula that
    -- gives one independent route per selected fact, counting duplicates.
    refinements : (b : Bare) → fiber forget b ≃ More (G.manifest p vs (native-fields b))
    refinements b = E.exact-origins b ∙ₑ clocks (G.manifest p vs (native-fields b)) (A.New.receipts d vs raw .fst b .snd)

    -- A single prior justified reading supplies the reference for every
    -- subsequent admitted computation. This is a section on full *plays*,
    -- stronger than agreement that each numeric result can occur.
    replay : base ≡ t → (b : Bare) → fiber forget b
    replay anchor b = invEq (refinements b) (inhabit anchor (G.manifest p vs (native-fields b)))

    same-words : (a : Full) → native-fields (forget a) ≡ rich-fields a
    same-words = E.keep-words

    replayed-words : ∀ anchor b → rich-fields (fst (replay anchor b)) ≡ native-fields b
    replayed-words anchor b = sym (same-words (fst (replay anchor b)))
      ∙ cong native-fields (snd (replay anchor b))

    -- Predicates on an execution observed by the discrete algebra retain
    -- both universal validity and mere reachability. Evidence-aware
    -- continuations may use the remaining fiber in refinements.
    module Query {j} (B : Bare → Type j) (anchor : base ≡ t) where
      forward-all : ((b : Bare) → B b) → (a : Full) → B (forget a)
      forward-all k a = k (forget a)

      backward-all : ((a : Full) → B (forget a)) → (b : Bare) → B b
      backward-all k b = subst B (snd (replay anchor b)) (k (fst (replay anchor b)))

      forward-some : ∥ Σ[ a ∈ Full ] B (forget a) ∥₁ → ∥ Σ Bare B ∥₁
      forward-some = Tr.map λ { (a , v) → forget a , v }

      backward-some : ∥ Σ Bare B ∥₁ → ∥ Σ[ a ∈ Full ] B (forget a) ∥₁
      backward-some = Tr.map λ { (b , v) → fst (replay anchor b) , subst B (sym (snd (replay anchor b))) v }
