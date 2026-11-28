{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSemanticEta where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Transport using (transportTransport⁻)
import PureLambdaNormal as L
import PureLambdaDirected as P
import GenerativeTelescope as S
import GenerativeReadback as R
import GenerativeWarrants

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module W = GenerativeWarrants.Model Key Ticket Answers
  module B = W.B
  module D = W.D

  -- The second projection closes its instantiation; pairing opens the
  -- same instantiation. Their round trip preserves a particular warrant.
  pair-eta : ∀ {Γ a b} {s : S.Tel Γ} {A : S.Ty Γ (a L.⊗ b)} {p}
    (V : S.Valid s) (d : S.Has s A p) (ρ : D.Env Γ) (η : W.WEnv s ρ) →
    PathP (λ i → B.El A ρ (D.sound (L.eq-eta-pair p) ρ i))
      (W.evalW d ρ η) (W.evalW (R.preserves V (P.pairEtaS p) d) ρ η)
  pair-eta {A = S.sigma A B'} {p} V d ρ η i =
    fst w , transportTransport⁻ (W.atLine B' (L.firstT p) ρ (snd (D.eval p ρ))) (snd w) (~ i)
    where w = W.evalW d ρ η
