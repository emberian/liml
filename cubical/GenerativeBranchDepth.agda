{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchDepth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (true; false)
import GenerativeTelescope as G
import GenerativeObservationSource as O
import GenerativeObservationSequence as Q
import GenerativeSequenceRun
import GenerativeBranchRun

length : ∀ {Addr Γ} {s : G.Tel Γ} → Q.Source Addr s → ℕ
length (Q.finish _) = 1
length (Q.followed _ rest) = suc (length rest)

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module S = GenerativeSequenceRun.Model Addr K T Answers using (Environment; supply; module Installed)
  private module B = GenerativeBranchRun.Model Addr K T Answers using (module M; module Installed)
  module Installed (table : B.M.Installation) where
    private module Old = S.Installed table using (run)
    private module VM = B.M.Installed table using (execute; module P)
    private module P = VM.P
    private module Install = B.M.Installation table
    Resident = P.Program (λ _ → B.M.Paid)

    -- This observable counts only independently answered ordinary
    -- requests; an instruction that inspects an earlier warrant counts zero.
    calls : ∀ {c} (p : Resident c) → P.Play p → ℕ
    calls (P.ret _) _ = 0
    calls (P.call (B.M.request _) f) (v , h) = suc (calls (f v) h)
    calls (P.call (B.M.read _ _) f) (v , h) = calls (f v) h

    Uniform : ∀ {c} → Resident c → Type ℓ
    Uniform p = (h h′ : P.Play p) → calls p h ≡ calls p h′

    private
      zero-route : (r : O.Instructions Addr B.M.Paid) (c : K) (h : P.Play (VM.execute r c)) →
        calls (VM.execute r c) h ≡ zero
      zero-route (O.send _) c _ = refl
      zero-route (O.inspect a p t f) c (g , h)
        with Install.observe c a (p .fst) (p .snd .fst) (p .snd .snd) g
      ... | true = zero-route t c h
      ... | false = zero-route f c h

      after-route : (r : O.Instructions Addr B.M.Paid) (c : K) (k : (x : K) → B.M.Paid → Resident x)
        (n : ℕ) (fixed : (x : K) (p : B.M.Paid) (h : P.Play (k x p)) → calls (k x p) h ≡ n)
        (h : P.Play (P.bind (VM.execute r c) k)) → calls (P.bind (VM.execute r c) k) h ≡ n
      after-route (O.send p) c k n fixed h = fixed c p h
      after-route (O.inspect a p t f) c k n fixed (g , h)
        with Install.observe c a (p .fst) (p .snd .fst) (p .snd .snd) g
      ... | true = after-route t c k n fixed h
      ... | false = after-route f c k n fixed h

    fixed-depth : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : S.Environment s) (c : K)
      (h : P.Play (Old.run src e c)) → calls (Old.run src e c) h ≡ length src
    fixed-depth {s = s} (Q.finish (O.ask p r)) (ρ , η) c ((t , w) , h) =
      cong suc (zero-route
        (O.map-operands (λ x → B.M.value x (B.M.D.extend ρ t)
           (B.M.W.extendW {s = s} {A = G.reply (O.Operand.key p)} η w)) r) (B.M.D.eval (O.Operand.key p) ρ) h)
    fixed-depth {s = s} (Q.followed (O.ask p r) rest) e@(ρ , η) c ((t , w) , h) =
      cong suc (after-route
        (O.map-operands (λ x → B.M.value x (B.M.D.extend ρ t)
           (B.M.W.extendW {s = s} {A = G.reply (O.Operand.key p)} η w)) r) (B.M.D.eval (O.Operand.key p) ρ)
        (λ x v → Old.run rest (S.supply s e v) x) (length rest)
        (λ x v → fixed-depth rest (S.supply s e v) x) h)

    uniform : ∀ {Γ} {s : G.Tel Γ} (src : Q.Source Addr s) (e : S.Environment s) (c : K) →
      Uniform (Old.run src e c)
    uniform src e c h k = fixed-depth src e c h ∙ sym (fixed-depth src e c k)
