{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationTransport where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as S
import GenerativeObservationSubstitution as Moving
import GenerativeWarrantStructural
import GenerativeLiftWarrants
import GenerativeReplayPayments

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module O = Moving.Model Addr K T Answers using (module M; module D; module W; module Move)
  open O using (module M; module D; module W)
  module Binder = GenerativeLiftWarrants.Model K T Answers using (sub-paid; under-sub-paid)
  module B = W.B
  module Law = GenerativeWarrantStructural.Model K T Answers using (substW; weakenW)

  module At {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ)
      (δ : D.Env Δ) (ν : W.WEnv t δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
      (q : B.EnvLine (D.subEnv σ δ) γ) (slots : Binder.sub-paid {s = s} {u = t} σ fit {δ} ν {γ} ξ q) where

    -- Both arity projections and the specific paid warrant move along
    -- their substitution paths; this also covers an external clock q.
    operand : (p : S.Operand s) → M.value (S.Substitution.operand σ fit p) δ ν ≡ M.value p γ ξ
    operand (S.pay k u kd ud) i = line k i , line u i , Law.substW {s = s} {u = t} {A = G.reply k} {t = u} σ fit ud δ ν γ ξ q slots i
      where
      line : ∀ {a} (x : L.Term Γ a) → D.eval (L.substT σ x) δ ≡ D.eval x γ
      line x = D.substitution σ x δ ∙ cong (D.eval x) (λ j v → q v j)

  module Installation (table : M.Installation) where
    module Run = M.Installed table using (start; module P)

    module For {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ)
      (δ : D.Env Δ) (ν : W.WEnv t δ) (γ : D.Env Γ) (ξ : W.WEnv s γ)
      (q : B.EnvLine (D.subEnv σ δ) γ) (slots : Binder.sub-paid {s = s} {u = t} σ fit {δ} ν {γ} ξ q)
      (f : S.Frame Addr s) where
      open S.Frame f
      private
        edge = At.operand {s = s} {t = t} σ fit δ ν γ ξ q slots head
        module Move = O.Move.Under table {s = s} {t = t} σ fit f δ ν γ ξ edge using (old; new; CallbackPaid; frame)

        -- The only additional witness is the incoming reply itself. The
        -- lifted substitution automatically carries the older scoped slots.
        enters : Move.CallbackPaid
        enters u {a} {b} path = At.operand {s = G.snoc s Move.old} {t = G.snoc t Move.new} (L.liftS σ) (Z.liftSub {T = s} {U = t} {A = Move.old} fit)
          (D.extend δ u) (W.extendW {s = t} {A = Move.new} ν a)
          (D.extend γ u) (W.extendW {s = s} {A = Move.old} ξ b) (B.under-sub σ δ γ q u)
          (Binder.under-sub-paid {s = s} {u = t} Law.weakenW σ fit {δ} ν {γ} ξ q slots {A = Move.old} u {h₀ = a} {h₁ = b} path)

      regraft : (cut : K) → Run.start (S.reindex σ fit f) δ ν cut ≡ Run.start f γ ξ cut
      regraft = Move.frame enters

    -- At an unconstrained receiving environment the canonical variable
    -- receipts are computed from σ. A pinned target can use For.regraft
    -- with its supplied slot tracks, retaining their higher path data.
    module Canonical {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ)
        (δ : D.Env Δ) (ν : W.WEnv t δ) (γ : D.Env Γ) (q : B.EnvLine (D.subEnv σ δ) γ) where
      private module Replay = GenerativeReplayPayments.Model.Replay K T Answers {s = s} {u = t} σ fit δ ν γ q using (canonical)
      ξ : W.WEnv s γ
      ξ = fst (fst Replay.canonical)

      private
        slots : Binder.sub-paid {s = s} {u = t} σ fit {δ} ν {γ} ξ q
        slots = snd (fst Replay.canonical)

      regraft : (f : S.Frame Addr s) (cut : K) →
        Run.start (S.reindex σ fit f) δ ν cut ≡ Run.start f γ ξ cut
      regraft = For.regraft {s = s} {t = t} σ fit δ ν γ ξ q slots
