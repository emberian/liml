{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsHigherExecution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; length)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_)
import ConversionSyntaxWordsHigher as Higher
import ConversionSyntaxWordsHigherTerms as Terms
import ConversionSyntaxWordsExecution as Execution

-- Start with an arbitrary typed term and its actual store of closures.
-- Compare the word worker assembled from beta/eta-normal code to running
-- the emitted lexical script with live history and capture pool separate.
module For (Frame Op Error : Type₀) (read : Frame → ℕ → Maybe ℕ) where
  private module T = Terms.For Op
  private module H = Higher.For Frame Op Error read
  module W = H.W

  module Run {Γ} (term : T.Expr Γ T.Script) (env : T.Store Γ)
      (current : Frame) (history pool : List Frame) (tape : List W.Entry) (budget : ℕ) where
    emitted = T.assemble-total term env
    normalized-code = T.Model.eval (T.L.embed (T.N.nf (T.elaborate term))) (T.readStore env)
    depth = suc (length history)
    start = H.raw current history pool tape budget

    worker = W.exec (Higher.link depth (length pool) normalized-code) start
    lexical = H.execute (fst emitted) current history pool tape budget

    correct : worker ≡ lexical
    correct =
      cong (λ p → W.exec (Higher.link depth (length pool) p) start) (T.normal-run (snd emitted)) ∙
      H.compile-exact (fst emitted) current history pool tape budget

    -- The private vat may branch on earlier requests or replies. Its
    -- chronological record includes attempted calls that refused.
    module WithVat {m} (Memory : W.State → Type m)
        (choose : (st : W.State) → Memory st → (c : W.Command st) →
          Σ[ a ∈ W.Answer ] Memory (W.next c a)) where
      private module A = W.Adaptive Memory choose
      replay : (s : Memory start) →
        PathP (λ i → A.Session (correct i)) (A.play worker s) (A.play lexical s)
      replay s i = A.play (correct i) s

      attempts : (s : Memory start) →
        A.attempts worker (fst (A.play worker s)) ≡ A.attempts lexical (fst (A.play lexical s))
      attempts s i = A.attempts (correct i) (fst (replay s i))

    -- A deterministic worker's actual receipt agrees with the independent
    -- word evaluator at the emitted code, including status, history, tape
    -- and fuel. The evaluator receives the new head and the selected cut.
    module Deterministic (act : Frame → Frame → Op → Error ⊎ Frame) where
      private module D = Execution.For Frame Op Error read act
      receipt = D.Vat.receipt worker
      source = Higher.link-prog depth (length pool) (fst emitted)

      report : (W.P.value worker receipt , W.P.end worker receipt) ≡ D.eval source start
      report = D.observed-receipt worker
        ∙ cong (λ p → D.observe (W.exec (Higher.link depth (length pool) p) start)) (T.normal-run (snd emitted))
        ∙ cong (λ tree → D.observe (W.exec tree start)) (sym (Higher.compile-link depth (length pool) (fst emitted)))
        ∙ cong D.observe (W.compile-exact source start) ∙ D.source-exact source start
