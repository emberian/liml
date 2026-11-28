{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchRun where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationDispatch
import GenerativeSequenceRun
import GenerativeBranchSource as B

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module M = GenerativeObservationDispatch.Model Addr K T Answers using (Paid; value; request; read; Installation; module Installation; module Installed; module D; module W)
  open GenerativeSequenceRun.Model Addr K T Answers public using (Environment; supply)

  object : ∀ {Γ} {s : G.Tel Γ} (h : O.Operand s) → Environment s → K
  object h (ρ , _) = M.D.eval (O.Operand.key h) ρ

  enter : ∀ {Γ} {s : G.Tel Γ} (h : O.Operand s) (e : Environment s) (t : T) →
    Answers (object h e) t → Environment (B.reply-scope s h)
  enter {s = s} h (ρ , η) t w = M.D.extend ρ t , M.W.extendW {s = s} {A = G.reply (O.Operand.key h)} η w

  subject : ∀ {Γ} {s : G.Tel Γ} → O.Operand s → Environment s → M.Paid
  subject x (ρ , η) = M.value x ρ η

  module Installed (table : M.Installation) where
    module VM = M.Installed table using (module P; branch; route)
    module P = VM.P
    Resident = P.Program (λ _ → M.Paid)

    mutual
      run : ∀ {Γ} {s : G.Tel Γ} → B.Block Addr s → Environment s → (c : K) → Resident c
      run (B.demand h r) e c = P.call (M.request (subject h e)) λ { (t , w) → route h r e t w (object h e) }

      route : ∀ {Γ} {s : G.Tel Γ} (h : O.Operand s) → B.Ways Addr s h →
        (e : Environment s) (t : T) → Answers (object h e) t → (c : K) → Resident c
      route h (B.finish p) e t w c = P.ret (subject p (enter h e t w))
      route {s = s} h (B.follow p rest) e t w c = run rest (supply s e (subject p (enter h e t w))) c
      route h (B.inspect a p y n) e t w c = P.call (M.read a paid) λ permit →
        VM.branch (M.Installation.observe table c a (paid .fst) (paid .snd .fst) (paid .snd .snd) permit)
          (route h y e t w c) (route h n e t w c)
        where paid = subject p (enter h e t w)
