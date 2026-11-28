{-# OPTIONS --cubical --safe --guardedness #-}
module DependentQueryChain where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit*)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentLanguage

-- A source program whose previous reply authorizes the next request. The
-- lexical links select the next question or construct a result at a new cut.
module Driver {ℓ : Level} (Key : Type ℓ) (Read : Key → Type ℓ) where
  module M = ResidentLanguage.Machine Key Read (λ x _ → x)
  open M

  Next = (q : Key) → Read q → Key
  Packet = Σ Key Read
  Seal = (q : Key) → Read q → Packet

  nextTy : ∀ {G} → Ty G (λ _ → Next)
  nextTy = piT name (piT (evidence top) name)
  sealTy : ∀ {G} → Ty G (λ _ → Seal)
  sealTy = piT name (piT (evidence top) (sigmaT name (evidence top)))

  private
    keep : ∀ {G A t} {B : Fam G} → Tm G A t →
           Tm (Σ G B) (λ z → A (fst z)) (λ z → t (fst z))
    keep t = inst t wk

  request : (n : ℕ) {G : Type ℓ} {Γ : Con G} {x q : G → Key}
    {u : (g : G) → Read (x g)} {k : G → Next} {e : G → Seal} →
    Tm G (λ g → Read (x g)) u → Tm G (λ _ → Key) q →
    Tm G (λ _ → Next) k → Tm G (λ _ → Seal) e → Body Γ x Read
  request zero {G} {q = q} {e = e} u key k seal =
    demand key u (first {B = λ z → Read (snd z)} packet)
                 (finish (second {B = λ z → Read (snd z)} packet))
    where
    packet : Tm (Σ G (λ g → Read (q g))) (λ _ → Packet)
                (λ z → e (fst z) (q (fst z)) (snd z))
    packet = app {B = λ _ → Packet}
               (app {B = λ z → Read (snd z) → Packet} (keep seal) (keep key)) top
  request (suc n) u key k seal =
    demand key u (keep key)
      (request n top (app (app (keep k) (keep key)) top) (keep k) (keep seal))

  Base = Σ (Unit* {ℓ} × Key) (λ z → Read (snd z))
  Frame = ((Base × Key) × Next) × Seal
  frameCon : Con Frame
  frameCon = extend (extend (extend (extend (extend empty name) (evidence top)) name) nextTy) sealTy

  start : Frame → Key
  start (((((z , x) , u) , q) , k) , e) = x
  startT : Tm Frame (λ _ → Key) start
  startT = keep (keep (keep (keep top)))

  resident : ℕ → Body frameCon start Read
  resident n = request n (keep (keep (keep top))) (keep (keep top)) (keep top) top

  image : ℕ → Image frameCon Read
  image n = archive start startT (evidence top) (resident n)
