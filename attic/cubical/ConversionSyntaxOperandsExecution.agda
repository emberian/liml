{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxOperandsExecution where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
import ConversionSyntaxReflected as Source
import ConversionSyntaxFocused as Focus
import ConversionSyntaxOperands as Operands

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module F = Focus.Over Atom Edge m
  module R = F.R
  module S = R.S

  module At (G : R.Gnd) where
    module V = Operands.Over.At Atom Edge m G
    module E = F.Execute G
    module P = E.P
    module Run = E.Run
    module M = R.O.Sem G

    -- A command prepared at a reconstructed frame needs a continuation
    -- for replies at that frame's request key. Reindex the whole function,
    -- including each succeeding cut, before issuing the actual command.
    module Call {Γ : S.Con} (A : P.World → Type m) (start : M.Env Γ → P.World)
        (op : (ρ : M.Env Γ) → P.Command (start ρ)) where
      Output : M.Env Γ → Type m
      Output ρ = P.Program A (start ρ)
      Tail : M.Env Γ → Type m
      Tail ρ = (v : P.Answer (start ρ) (op ρ)) → P.Program A (P.next (start ρ) (op ρ) v)

      from-frame : ∀ {γ} → (Σ[ ρ ∈ M.Env Γ ] ρ ≡ γ) → Tail γ → Output γ
      from-frame (ρ , p) k =
        subst Output p (P.call (op ρ) (subst Tail (sym p) k))

      issue : ∀ {γ} (frame : Σ[ ρ ∈ M.Env Γ ] ρ ≡ γ) →
        (i : I) → Tail γ → Output γ
      issue (ρ , p) i k = transp (λ j → Output (p (i ∨ j))) i
        (P.call (op (p i)) (transp (λ j → Tail (p (i ∨ ~ j))) i k))

    query : ∀ {Γ x} (tag : Source.Channel) (q : S.Key Γ) →
      S.Tm Γ (S.reply (S.gate x q)) → (r : S.Key (Γ S.▻ S.reply q)) →
      (ρ : M.Env Γ) → P.Command (M.val-key x ρ)
    query tag q w r ρ = Run.query tag (M.val-key q ρ , M.val w ρ , λ v → M.val-key r (ρ , v))

    travel : ∀ {Γ} {x y : S.Key Γ} → x ≡ y →
      (ρ : M.Env Γ) → P.Command (M.val-key x ρ)
    travel p ρ = Run.travel _ (cong (λ q → M.val-key q ρ) p)

    -- The executor reads actual operand instructions. Frame certificates
    -- only convert the types of inputs and outputs at the request boundary.
    run : ∀ {Ω x A} → F.Focused Ω x A → (row : Ω G) → P.Program (A G row) (x G row)
    run (F.finish t) row = P.ret (fst (V.reg t row))
    run (F.test e b t f) row with lower (M.val b (fst (V.env e row)))
    ... | true = run t row
    ... | false = run f row
    run (F.send {x = x} {A} tag e q w r next) row =
      Call.from-frame (A G row) (M.val-key x) (query tag q w r) (V.env e row)
        (λ v → run next (row , v))
    run (F.travel {x = x} {A = A} e p next) row =
      Call.from-frame (A G row) (M.val-key x) (travel p) (V.env e row)
        (λ _ → run next row)
    run (F.yes e t f i) row = run t row
    run (F.no e t f i) row = run f row

    -- At zero each operand is the result of interpreting its instructions.
    -- At one its certified path reaches the specified index. The transports
    -- above reduce to identity on that endpoint, also on the literal branch
    -- equations of the focused syntax.
    machine : (i : I) → ∀ {Ω x A} →
      F.Focused Ω x A → (row : Ω G) → P.Program (A G row) (x G row)
    machine i (F.finish t) row = P.ret (snd (V.reg t row) i)
    machine i (F.test e b t f) row with lower (M.val b (snd (V.env e row) i))
    ... | true = machine i t row
    ... | false = machine i f row
    machine i (F.send {x = x} {A} tag e q w r next) row =
      Call.issue (A G row) (M.val-key x) (query tag q w r) (V.env e row) i
        (λ v → machine i next (row , v))
    machine i (F.travel {x = x} {A = A} e p next) row =
      Call.issue (A G row) (M.val-key x) (travel p) (V.env e row) i
        (λ _ → machine i next row)
    machine i (F.yes e t f j) row = machine i t row
    machine i (F.no e t f j) row = machine i f row

    private
      start : ∀ {Ω x A} (t : F.Focused Ω x A) (row : Ω G) → run t row ≡ machine i0 t row
      start (F.finish _) _ = refl
      start (F.test e b t f) row with lower (M.val b (fst (V.env e row)))
      ... | true = start t row
      ... | false = start f row
      start (F.send {x = x} {A} tag e q w r next) row =
        cong (Call.from-frame (A G row) (M.val-key x) (query tag q w r) (V.env e row))
          (funExt (λ v → start next (row , v)))
      start (F.travel {x = x} {A = A} e p next) row =
        cong (Call.from-frame (A G row) (M.val-key x) (travel p) (V.env e row))
          (funExt (λ _ → start next row))
      start (F.yes e t f i) row = start t row
      start (F.no e t f i) row = start f row

      endpoint : ∀ {Ω x A} (t : F.Focused Ω x A) (row : Ω G) → machine i1 t row ≡ E.exec t row
      endpoint (F.finish _) _ = refl
      endpoint (F.test {γ = γ} e b t f) row with lower (M.val b (γ G row))
      ... | true = endpoint t row
      ... | false = endpoint f row
      endpoint (F.send {γ = γ} tag e q w r next) row i =
        P.call (query tag q w r (γ G row)) (λ v → endpoint next (row , v) i)
      endpoint (F.travel {γ = γ} e p next) row i =
        P.call (travel p (γ G row)) (λ _ → endpoint next row i)
      endpoint (F.yes e t f i) row = endpoint t row
      endpoint (F.no e t f i) row = endpoint f row

    adequate : ∀ {Ω x A} (t : F.Focused Ω x A) (row : Ω G) → run t row ≡ E.exec t row
    adequate t row = start t row ∙ (λ i → machine i t row) ∙ endpoint t row
