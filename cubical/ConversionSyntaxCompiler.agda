{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxCompiler where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
import ConversionSyntaxFocused
import ConversionSyntaxRegisters

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module F = ConversionSyntaxFocused.Over Atom Edge m
  open F
  open R

  module At (G : Gnd) where
    module Eval = Execute G
    open Eval using (exec)
    module Run = Src.Run G
    module P = Run.L.P

    Tail : ∀ {Ω Γ} → Val (Frame Ω Γ) → S.Ty (S.names Γ) → Result Ω → Type m
    Tail {Ω} γ a A = (row : Ω G) (z : O.Ground.World G) → O.Sem.El G a (γ G row , z) → P.Program (A G row) z

    Agrees : ∀ {Ω Γ γ a A} → Kont {Ω} {Γ} γ a A → Tail γ a A → Type universe
    Agrees {Ω} {Γ} {γ} {a} {A} k resume = ∀ {Θ π} (i : Extension Ω Θ π)
      {z : Val (Clock Θ)} (key : Register Θ (Clock Θ) z)
      {v} (value : Register Θ (λ G row → O.Sem.El G a (γ G (π G row) , z G row)) v)
      (row : Θ G) → exec (k i key value) row ≡ resume (π G row) (z G row) (v G row)

    correct : ∀ {Ω Γ x a A γ} (s : Src.Code Γ x a) (e : Env Ω Γ γ)
      (k : Kont γ a A) (resume : Tail γ a A) → Agrees {Ω} {Γ} {γ} {a} {A} k resume → (row : Ω G)
      → exec (lowerᶜ s e k) row ≡ P.bind (Run.run s (γ G row)) (resume row)
    correct {x = x} (Src.returnᶜ t) e k resume agrees row =
      agrees same (from-key e x) (from-term e t) row
    correct {γ = γ} (Src.inspect b t f) e k resume agrees row with lower (O.Sem.val G b (γ G row))
    ... | true = correct t e k resume agrees row
    ... | false = correct f e k resume agrees row
    correct {γ = γ} (Src.ask tag q w r s) e k resume agrees row i = P.call
      (Run.query tag (keyAt γ q G row , O.Sem.val G w (γ G row) , λ v → O.Sem.val-key G r (γ G row , v)))
      (λ v → correct s (local (save e) newest)
        (λ j z a → k (further (later same) j) z a) (λ pair → resume (fst pair))
        (λ j z a → agrees (further (later same) j) z a) (row , v) i)
    correct {γ = γ} (Src.cross y p t) e k resume agrees row i =
      P.call (Run.travel _ (cong (λ q → keyAt γ q G row) p)) (λ _ → correct t e k resume agrees row i)
    correct {A = A} {γ = γ} (Src.letᶜ b s k) e h resume agrees row =
      correct s e (λ i z v → lowerᶜ k (local (named (retain i e) z) v)
                              (λ j w a → h (further i j) w a))
        (λ row z v → P.bind (Run.run k ((γ G row , z) , v)) (resume row))
        (λ {π = π} i z v → correct k (local (named (retain i e) z) v)
          (λ j w a → h (further i j) w a) (λ row → resume (π G row))
          (λ j w a → agrees (further i j) w a)) row
      ∙ sym (P.bind-assoc (Run.run s (γ G row)) (λ z v → Run.run k ((γ G row , z) , v)) (resume row))
    correct (Src.yesᶜ t f i) e k resume agrees row = correct t e k resume agrees row
    correct (Src.noᶜ t f i) e k resume agrees row = correct f e k resume agrees row

    compile-exact : ∀ {Γ x a} (s : Src.Code Γ x a) (γ : O.Sem.Env G Γ)
      → exec (compile s) γ ≡ Run.run s γ
    compile-exact {Γ} s γ =
      correct s (entry Γ) (λ _ _ → finish) (λ _ _ → P.ret) (λ _ _ _ _ → refl) γ
      ∙ P.bind-unit (Run.run s γ)
