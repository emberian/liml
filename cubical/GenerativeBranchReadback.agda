{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchReadback where

open import Cubical.Foundations.Prelude
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaSoundness as N
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeObservationAlignment as Align
import GenerativeSequenceNormalization as Norm
import GenerativePaidConversion
import GenerativeBranchSource as B
import GenerativeBranchRun
import GenerativeBranchArchive as Wire

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private
    module S = GenerativeBranchRun.Model Addr K T Answers using (module M; Environment; supply; enter; subject; object; module Installed)
    module E = Align.Model Addr K T Answers using (module Edits; module Env)
    module Law = GenerativePaidConversion.Model K T Answers using (agreement)
    module D = S.M.D

  -- An independent typing of the normalized head can bind the entering
  -- reply at a different source type. Track that particular reply along
  -- the conversion of its key and relate every captured older warrant.
  module Head {Γ} {s : G.Tel Γ} (V : G.Valid s) (p : O.Operand s)
      (h : A.At.InputOK s (A.quoteInput p)) (e : S.Environment s) where
    opened = A.At.openInput s (A.quoteInput p) h
    private
      σ = E.Env.same-slots s (fst e) (snd e)
      module Before = E.Edits.At Law.agreement V V (fst e) (snd e) (snd e) σ
    key = D.sound (N.normalizes (O.Operand.key p)) (fst e)
    paid : S.subject p e ≡ S.subject opened e
    paid = Before.operand (Norm.operand {u = s} p h)

    module Under (t : T) {w₀ : Answers (key i0) t} {w₁ : Answers (key i1) t}
        (line : PathP (λ i → Answers (key i) t) w₀ w₁) where
      private
        before = S.enter p e t w₀
        later = S.enter opened e t w₁
        V₀ = G.snocV V (G.replyF (O.Operand.key-typed p))
        V₁ = G.snocV V (G.replyF (fst h))
        slots = E.Env.bind-slots {s = s} {u = s} {ρ = fst e} {η = snd e} {ξ = snd e}
          σ (G.eq-reply (N.normalizes (O.Operand.key p))) t line
        module After = E.Edits.At Law.agreement V₀ V₁ (fst before) (snd before) (snd later) slots

      receipt : (d : O.Operand (B.reply-scope s p))
        (g : A.At.InputOK (Wire.incoming s (A.quoteInput p)) (A.quoteInput d)) →
        S.subject d before ≡ S.subject (A.At.openInput (Wire.incoming s (A.quoteInput p)) (A.quoteInput d) g) later
      receipt d g = After.operand (Norm.operand {u = Wire.incoming s (A.quoteInput p)} d g)

  module Installed (table : S.M.Installation) where
    private module R = S.Installed table using (run; route; Resident; module P; module VM)

    mutual
      -- The demand head remains observable at every stage of conversion.
      -- The program path gives the receiver freedom to provide any
      -- entering reply and every subsequent installed-method permit.
      same : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (b : B.Block Addr s)
        (h : Wire.Receipt s (Wire.archive b)) (e : S.Environment s) (c : K) →
        R.run b e c ≡ R.run (Wire.reopen s (Wire.archive b) h) e c
      same V (B.demand p r) (h , g) e c i = R.P.call (S.M.request (H.paid i))
        λ { (t , w) → callback t i w }
        where
        module H = Head V p h e
        callback : (t : T) → PathP (λ j → Answers (H.key j) t → R.Resident (H.key j))
          (λ w → R.route p r e t w (H.key i0))
          (λ w → R.route H.opened (Wire.openWays _ (Wire.quoteWays r) h g) e t w (H.key i1))
        callback t = funExtNonDep {A = λ j → Answers (H.key j) t} {B = λ j → R.Resident (H.key j)}
          (λ line → ways V p h e t line r g H.key)

      ways : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (p : O.Operand s)
        (h : A.At.InputOK s (A.quoteInput p)) (e : S.Environment s) (t : T)
        {w₀ : Answers (Head.key V p h e i0) t} {w₁ : Answers (Head.key V p h e i1) t}
        (pay : PathP (λ i → Answers (Head.key V p h e i) t) w₀ w₁)
        (r : B.Ways Addr s p) (ok : Wire.WayReceipt s (Wire.quoteWays r))
        {c c′ : K} (clock : c ≡ c′) → PathP (λ i → R.Resident (clock i))
          (R.route p r e t w₀ c)
          (R.route (Head.opened V p h e) (Wire.openWays s (Wire.quoteWays r) h ok) e t w₁ c′)
      ways V p h e t pay (B.finish d) g clock i = R.P.ret (Head.Under.receipt V p h e t pay d g i)
      ways {s = s} V p h e t pay (B.follow d b) (g , ok) clock i =
        same (Q.output-valid V) b ok (S.supply s e (Head.Under.receipt V p h e t pay d g i)) (clock i) i
      ways V p h e t pay (B.inspect a d y n) (g , yOk , nOk) clock i =
        R.P.call (S.M.read a paid) λ permit →
          R.VM.branch (S.M.Installation.observe table (clock i) a (paid .fst) (paid .snd .fst) (paid .snd .snd) permit)
            (ways V p h e t pay y yOk clock i) (ways V p h e t pay n nOk clock i)
        where paid = Head.Under.receipt V p h e t pay d g i
