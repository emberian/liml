{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationReopen where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationDispatch as Run
import GenerativeObservationArchive as A
import GenerativeNormalWarrants

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = Run.Model Addr K T Answers using (Installation; module Installed; request; value; Paid; module W; module D)
  open GenerativeNormalWarrants.Model K T Answers using (normal-agrees)

  module In {Γ} (s : G.Tel Γ) (ρ : M.D.Env Γ) (η : M.W.WEnv s ρ) where
    -- Independent checks of a received normal can choose distinct
    -- derivations. At the same paid environment they produce the same
    -- actual warrant, even when the method is allowed to inspect it.
    input : (x : A.Input Γ) (h k : A.At.InputOK s x) →
      M.value (A.At.openInput s x h) ρ η ≡ M.value (A.At.openInput s x k) ρ η
    input (A.pair k t) h l i = M.D.eval (L.embed k) ρ , M.D.eval (L.embed t) ρ ,
      normal-agrees t (snd h) (snd l) ρ η i

    tree : (w : A.Tree Addr Γ) (h k : A.At.TreeOK s w) →
      S.map-operands (λ p → M.value p ρ η) (A.At.openTree s w h) ≡
      S.map-operands (λ p → M.value p ρ η) (A.At.openTree s w k)
    tree (S.send d) h k i = S.send (input d h k i)
    tree (S.inspect a p l r) (h , hl , hr) (k , kl , kr) i =
      S.inspect a (input p h k i) (tree l hl kl i) (tree r hr kr i)

  module Installed (table : M.Installation) where
    private module VM = M.Installed table using (start; execute; module P)

    -- The equality is of open resident programs. It quantifies over
    -- every arriving receipt and every later authorization. Receipt
    -- witnesses inside the run can still distinguish the two arms.
    recheck : ∀ {Γ} {s : G.Tel Γ} (f : A.Frame Addr Γ) (h k : A.Receiver.Receipt s f)
      (ρ : M.D.Env Γ) (η : M.W.WEnv s ρ) (cut : K) →
      VM.start (A.Receiver.reopen s f h) ρ η cut ≡ VM.start (A.Receiver.reopen s f k) ρ η cut
    recheck {s = s} (A.ask d@(A.pair key token) after) (h , r) (k , v) ρ η cut i =
      VM.P.call (M.request (In.input s ρ η d h k i)) λ { (t , w) →
        VM.execute (In.tree (G.snoc s bound) (M.D.extend ρ t) (M.W.extendW {s = s} {A = bound} η w)
          after r v i) (M.D.eval (L.embed key) ρ) }
      where bound = G.reply (L.embed key)
