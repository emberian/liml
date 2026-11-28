{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBoundTable where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
import ConversionSyntaxReflected as C
import ReflectedProgram

-- There is one cut and one possible ticket. A resident can still choose
-- either channel, publish any visible crossing, and return either bit.
-- Starting with a warrant, first-order source reifies every relative tree
-- at this interface. No depth certificate is required by the algorithm.
module OneTicket {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module K = C.Source Atom Edge
  module O = K.O
  module S = O.S

  ground : O.Ground ℓ-zero
  O.Ground.World ground = Unit
  O.Ground.Ticket ground _ = Unit
  O.Ground.policy ground _ _ = tt
  O.Ground.point ground _ = tt
  O.Ground.edge ground _ _ _ = refl

  module R = K.Run ground
  module P = R.L.P
  Bits = λ (_ : Unit) → Lift {j = ℓ-zero} Bool
  Program = P.Program Bits tt

  private
    Warrant : ∀ {Γ} → S.Key Γ → Type ℓ
    Warrant {Γ} x = S.Tm Γ (S.reply (S.gate x x))

    keep-warrant : ∀ {Γ} (x : S.Key Γ) → Warrant x →
                   Warrant (S.at x (S.drop {a = S.reply x}))
    keep-warrant x w = subst (S.Tm _) (S.reply-pull (S.gate x x) S.drop ∙
      cong S.reply (S.gate-pull x x S.drop)) (S.inst w S.drop)

    -- The two exits are source terms in the output telescope. Weakening
    -- those terms under a request retains the source's dependent result.
    Exit : ∀ {Γ} → S.Ty (S.names Γ) → Type ℓ
    Exit {Γ} a = Bool → S.Tm (S.names Γ) a

    author : ∀ {Γ a} (p : Program) (x : S.Key Γ) → Warrant x → Exit a → K.Code Γ x a
    author (P.ret b) x w out = K.returnᶜ (S.inst (out (lower b)) (S.plug x))
    author (P.call (R.query tag o) f) x w out = K.ask tag x w (S.at x S.drop)
      (author (f tt) (S.at x S.drop) (keep-warrant x w) (λ b → S.inst (out b) (S.lift-name S.drop)))
    author (P.call (R.travel y path) f) x w out = K.cross x refl (author (f tt*) x w out)

    realizes : ∀ {Γ a} (p : Program) (x : S.Key Γ) (w : Warrant x) (out : Exit a) (γ : R.M.Env Γ) →
      R.run (author p x w out) γ ≡ P.bind p (λ z b → P.ret (R.M.val (out (lower b)) (γ , z)))
    realizes (P.ret b) x w out γ = refl
    realizes (P.call (R.query tag o) f) x w out γ i = P.call (R.query tag o) λ v →
      realizes (f v) (S.at x S.drop) (keep-warrant x w) (λ b → S.inst (out b) (S.lift-name S.drop)) (γ , v) i
    realizes (P.call (R.travel y path) f) x w out γ i = P.call (R.travel y path) λ v →
      realizes (f v) x w out γ i

  reify : ∀ {Γ} (x : S.Key Γ) → Warrant x → Program → K.Code Γ x (S.bool (S.names Γ))
  reify x w p = author p x w S.bit

  section : ∀ {Γ} (x : S.Key Γ) (w : Warrant x) (p : Program) (γ : R.M.Env Γ) →
            R.run (reify x w p) γ ≡ p
  section x w p γ = realizes p x w S.bit γ ∙ P.bind-unit p

  -- Readable Boolean fields can select a whole continuation, including
  -- its future channels and crossings. The table may have distinct
  -- reachable programs at every assignment of the fields.
  read : ∀ {Γ n} → Vec (S.Tm Γ (S.bool Γ)) n → R.M.Env Γ → Vec Bool n
  read [] γ = []
  read (b ∷ bs) γ = lower (R.M.val b γ) ∷ read bs γ

  table : ∀ {Γ n} (x : S.Key Γ) → Warrant x → Vec (S.Tm Γ (S.bool Γ)) n →
          (Vec Bool n → Program) → K.Code Γ x (S.bool (S.names Γ))
  table x w [] f = reify x w (f [])
  table x w (b ∷ bs) f = K.inspect b (table x w bs (λ vs → f (true ∷ vs)))
                                     (table x w bs (λ vs → f (false ∷ vs)))

  lookup-correct : ∀ {Γ n} (x : S.Key Γ) (w : Warrant x) (bs : Vec (S.Tm Γ (S.bool Γ)) n)
                       (f : Vec Bool n → Program) (γ : R.M.Env Γ) →
                   R.run (table x w bs f) γ ≡ f (read bs γ)
  lookup-correct x w [] f γ = section x w (f []) γ
  lookup-correct x w (b ∷ bs) f γ with lower (R.M.val b γ)
  ... | true = lookup-correct x w bs (λ vs → f (true ∷ vs)) γ
  ... | false = lookup-correct x w bs (λ vs → f (false ∷ vs)) γ

-- The required warrant is inhabited at the existing clock-receipt
-- interface. Applying reification there adds no external parameters.
module Resident where
  module I = OneTicket Unit (λ _ _ → Unit)
  module H = ReflectedProgram.ClockReceipt
  environment : I.R.M.Env H.Γ
  environment = tt* , tt

  reconstruct : (p : I.Program) → Σ[ c ∈ I.K.Code H.Γ H.clock (I.S.bool (I.S.names H.Γ)) ]
                I.R.run c environment ≡ p
  reconstruct p = I.reify H.clock H.permit p , I.section H.clock H.permit p environment
