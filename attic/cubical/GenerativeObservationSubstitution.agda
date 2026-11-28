{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Functions.FunExtEquiv using (funExtDep)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as S
import GenerativeObservationDispatch as Run

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = Run.Model Addr K T Answers
  module W = M.W
  module D = W.D

  module Move (table : M.Installation) {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ}
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ)
      (f : S.Frame Addr s) (δ : D.Env Δ) (ν : W.WEnv t δ) (γ : D.Env Γ) (ξ : W.WEnv s γ) where
    module R = M.Installed table
    open S.Frame f
    head-path-type = M.value (S.Substitution.operand σ fit head) δ ν ≡ M.value head γ ξ

    -- Reindexing a callback moves BOTH the accepted response family and
    -- the world where each guarded read will request its own capability.
    module Under (head-path : head-path-type) where
      clock : D.eval (L.substT σ (S.Operand.key head)) δ ≡ D.eval (S.Operand.key head) γ
      clock i = head-path i .fst
      old = G.reply (S.Operand.key head)
      new = G.subTy σ old
      σ⁺ = L.liftS {A = L.ticket} σ
      fit⁺ = Z.liftSub {T = s} {U = t} {A = old} fit

      -- This boundary states what the transported arriving receipt means
      -- *to the authored operands* in the two extended paid scopes.
      CallbackPaid : Type ℓ
      CallbackPaid = (u : T) {h : Answers (clock i0) u} {k : Answers (clock i1) u} →
        PathP (λ i → Answers (clock i) u) h k →
        (p : S.Operand (G.snoc s old)) →
        M.value (S.Substitution.operand σ⁺ fit⁺ p)
          (D.extend δ u) (W.extendW {s = t} {A = new} ν h) ≡
        M.value p (D.extend γ u) (W.extendW {s = s} {A = old} ξ k)

      frame : CallbackPaid → (cut : K) →
        R.start (S.reindex σ fit f) δ ν cut ≡ R.start f γ ξ cut
      frame callback cut i = R.P.call (M.request (head-path i)) λ { (u , a) → step u i a }
        where
        step : (u : T) → PathP (λ j → Answers (clock j) u → R.P.Program (λ _ → M.Paid) (clock j))
          (λ a → R.route (S.Substitution.route σ⁺ fit⁺ after) (D.extend δ u)
            (W.extendW {s = t} {A = new} ν a) (clock i0))
          (λ a → R.route after (D.extend γ u) (W.extendW {s = s} {A = old} ξ a) (clock i1))
        step u = funExtDep {A = λ j → Answers (clock j) u}
          {B = λ j _ → R.P.Program (λ _ → M.Paid) (clock j)} λ {a} {b} edge →
          λ j → R.execute (trees a b edge j) (clock j)
          where
          trees : (a : Answers (clock i0) u) (b : Answers (clock i1) u)
            (edge : PathP (λ j → Answers (clock j) u) a b) →
            S.map-operands (λ p → M.value p (D.extend δ u) (W.extendW {s = t} {A = new} ν a))
              (S.Substitution.route σ⁺ fit⁺ after) ≡
            S.map-operands (λ p → M.value p (D.extend γ u) (W.extendW {s = s} {A = old} ξ b)) after
          trees a b edge = S.map-compose (S.Substitution.operand σ⁺ fit⁺)
            (λ p → M.value p (D.extend δ u) (W.extendW {s = t} {A = new} ν a)) after
            ∙ (λ j → S.map-operands (λ p → callback u edge p j) after)
