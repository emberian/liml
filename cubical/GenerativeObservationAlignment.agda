{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationAlignment where

open import Cubical.Foundations.Prelude
open import Cubical.Functions.FunExtEquiv using (funExtNonDep)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationDispatch
import GenerativePaidComparison

-- The comparisons concern source operands. Each side supplies its own
-- derivation and can use a differently presented receiving telescope.
record OperandEdit {Γ} {s u : G.Tel Γ} (p : S.Operand s) (q : S.Operand u) : Type where
  constructor operands
  field
    key : S.Operand.key p L.≈ S.Operand.key q
    ticket : S.Operand.ticket p L.≈ S.Operand.ticket q

data TreeEdit {Addr Γ} {s u : G.Tel Γ} : S.Route Addr s → S.Route Addr u → Type where
  send : ∀ {p q} → OperandEdit p q → TreeEdit (S.send p) (S.send q)
  inspect : ∀ {a b p q l r l′ r′} → a ≡ b → OperandEdit p q →
    TreeEdit l l′ → TreeEdit r r′ → TreeEdit (S.inspect a p l r) (S.inspect b q l′ r′)

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module C = GenerativePaidComparison.Model K T Answers
  module M = GenerativeObservationDispatch.Model Addr K T Answers
  module W = C.W
  module D = C.D
  module Env = C.S

  module Edits (compare : C.Comparison) where
    module At {Γ} {s u : G.Tel Γ} (V : G.Valid s) (X : G.Valid u) (ρ : D.Env Γ)
        (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) (paid : Env.Slots s u ρ η ξ) where
      operand : {p : S.Operand s} {q : S.Operand u} →
        OperandEdit p q → M.value p ρ η ≡ M.value q ρ ξ
      operand {p} {q} (operands k t) i = D.sound k ρ i , D.sound t ρ i ,
        compare V X (G.eq-reply k) t (S.Operand.paid p) (S.Operand.paid q) ρ η ξ paid i

      runTree : {r : S.Route Addr s} {v : S.Route Addr u} → TreeEdit r v →
        S.map-operands (λ p → M.value p ρ η) r ≡ S.map-operands (λ p → M.value p ρ ξ) v
      runTree (send d) i = S.send (operand d i)
      runTree (inspect a d l r) i = S.inspect (a i) (operand d i) (runTree l i) (runTree r i)

    module Installed (table : M.Installation) where
      module VM = M.Installed table

      -- An independent edit of every key, ticket, and method address
      -- yields a path of actual open programs for any installed queries.
      -- The same external clock path indexes the resulting programs.
      start : ∀ {Γ} {s u : G.Tel Γ} (V : G.Valid s) (X : G.Valid u)
        {p : S.Operand s} {q : S.Operand u} (e : OperandEdit p q)
        {r : S.Route Addr (G.snoc s (G.reply (S.Operand.key p)))}
        {v : S.Route Addr (G.snoc u (G.reply (S.Operand.key q)))} → TreeEdit r v →
        (ρ : D.Env Γ) (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) → Env.Slots s u ρ η ξ →
        {c d : K} (clock : c ≡ d) → PathP (λ i → VM.P.Program (λ _ → M.Paid) (clock i))
          (VM.start (S.ask p r) ρ η c) (VM.start (S.ask q v) ρ ξ d)
      start {s = s} {u} V X {p} {q} e {r} {v} route ρ η ξ paid clock i =
        VM.P.call (M.request (At.operand V X ρ η ξ paid e i)) λ { (t , w) → next t i w }
        where
        module E = OperandEdit e
        key = D.sound E.key ρ
        V′ = G.snocV V (G.replyF (S.Operand.key-typed p))
        X′ = G.snocV X (G.replyF (S.Operand.key-typed q))
        left : (t : T) → Answers (key i0) t → W.WEnv (G.snoc s (G.reply (S.Operand.key p))) (D.extend ρ t)
        left t h = W.extendW {s = s} {A = G.reply (S.Operand.key p)} {ρ} {t} η h
        right : (t : T) → Answers (key i1) t → W.WEnv (G.snoc u (G.reply (S.Operand.key q))) (D.extend ρ t)
        right t h = W.extendW {s = u} {A = G.reply (S.Operand.key q)} {ρ} {t} ξ h

        output : (t : T) {h : Answers (key i0) t} {l : Answers (key i1) t}
          (pay : PathP (λ j → Answers (key j) t) h l) →
          PathP (λ j → VM.P.Program (λ _ → M.Paid) (key j))
            (VM.route r (D.extend ρ t) (left t h) (key i0)) (VM.route v (D.extend ρ t) (right t l) (key i1))
        output t {h} {l} pay j = VM.execute (At.runTree V′ X′ (D.extend ρ t) (left t h) (right t l)
            (Env.bind-slots {s = s} {u = u} {ρ = ρ} {η = η} {ξ = ξ} paid (G.eq-reply E.key) t pay) route j) (key j)

        next : (t : T) → PathP (λ j → Answers (key j) t → VM.P.Program (λ _ → M.Paid) (key j))
          (λ h → VM.route r (D.extend ρ t) (left t h) (key i0)) (λ l → VM.route v (D.extend ρ t) (right t l) (key i1))
        next t = funExtNonDep {A = λ j → Answers (key j) t} {B = λ j → VM.P.Program (λ _ → M.Paid) (key j)} (output t)

      -- A receiver can also arrive at a different erased environment.
      -- Keep the particular rehydration of its paid slots observable
      -- while the externally chosen clock path fixes the program index.
      tracked : ∀ {Γ} {s u : G.Tel Γ} (V : G.Valid s) (X : G.Valid u)
        {p : S.Operand s} {q : S.Operand u} (e : OperandEdit p q)
        {r : S.Route Addr (G.snoc s (G.reply (S.Operand.key p)))}
        {v : S.Route Addr (G.snoc u (G.reply (S.Operand.key q)))} → TreeEdit r v →
        (ρ : D.Env Γ) (η : W.WEnv s ρ) (ξ : W.WEnv u ρ) → Env.Slots s u ρ η ξ →
        (later : VM.Scope u) → Path (VM.Scope u) (ρ , ξ) later → {c d : K} (clock : c ≡ d) →
        PathP (λ i → VM.P.Program (λ _ → M.Paid) (clock i))
          (VM.start (S.ask p r) ρ η c) (VM.start (S.ask q v) (fst later) (snd later) d)
      tracked V X {q = q} e {v = v} edit ρ η ξ paid later path {d = d} clock =
        start V X e edit ρ η ξ paid clock ▷
        (λ i → VM.start (S.ask q v) (fst (path i)) (snd (path i)) d)


