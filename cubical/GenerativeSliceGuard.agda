{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSliceGuard where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber; invEq; secEq)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; Unit*; tt*)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeAnnotatedRequest as A
import GenerativeRequestGate as Gate
import GenerativeRequestSlice as Slice
import GenerativeSupportMask as Mask
import GenerativeSupportClosure as Closure
import GenerativeSliceWorlds as Worlds
import GenerativeEmbedding as Emb

open import GenerativeSliceGuardSource using (ambient; cut; visible-mask)

-- The hidden receipt for true has two possible witnesses. A hidden
-- receipt for false has none. Ticket data itself carries a single value.
Evidence : Bool → Type
Evidence true = Bool
Evidence false = ⊥

Answers : Bool → Unit → Type
Answers b _ = Evidence b

private module E = Emb.Model Bool Unit Answers using (worlds; module I; module D)
module M = Worlds.Model Bool Unit Answers using (module At)
private
  retained : Closure.Closed cut visible-mask
  retained = ((tt , tt) , (tt , tt)) , Mask.least (Mask.mark {a = L.ticket} (Mask.mark {a = L.key} Mask.nil true) true)

module W = M.At cut visible-mask retained using
  (Visible; Full; project; Repairs; rehydrate; world-extensions; short; keep)

visible : Bool → W.Visible
visible b = (((tt* , true , tt*) , tt , true) , b , tt*)

no-repair : W.Repairs (visible false) → ⊥
no-repair ((ρ , track) , hidden) = subst Evidence (λ i → track i L.vz) (snd hidden)

cannot-rehydrate : fiber W.project (visible false) → ⊥
cannot-rehydrate f = no-repair (fst (W.world-extensions _) f)

private
  ρ : E.D.Env ambient
  ρ L.vz = tt
  ρ (L.vs v) = E.I.env (E.worlds W.short) (visible true) v

  coordinates : Path (E.D.Env (Mask.select visible-mask)) (W.keep ρ) (E.I.env (E.worlds W.short) (visible true))
  coordinates i v = same v i
    where
    same : ∀ {a} (v : L.Var (Mask.select visible-mask) a) → W.keep ρ v ≡ E.I.env (E.worlds W.short) (visible true) v
    same L.vz = refl
    same (L.vs L.vz) = refl
    same (L.vs (L.vs L.vz)) = refl

repair : Bool → W.Repairs (visible true)
repair bit = (ρ , coordinates) , tt* , bit

private
  read : (b : Bool) → Evidence b → Bool
  read true bit = bit
  read false ()

  stored-bit : W.Repairs (visible true) → Bool
  stored-bit ((δ , track) , h) = read (δ (L.vs L.vz)) (snd h)

restored : Bool → fiber W.project (visible true)
restored bit = invEq (W.world-extensions _) (repair bit)

different-rehydrations : restored false ≡ restored true → ⊥
different-rehydrations p = false≢true (cong stored-bit
  (sym (secEq (W.world-extensions _) (repair false)) ∙
   cong (fst (W.world-extensions _)) p ∙ secEq (W.world-extensions _) (repair true)))
