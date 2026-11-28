{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxFocused where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
import ConversionSyntaxReflected as C
import ConversionSyntaxRegisters

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module R = ConversionSyntaxRegisters.Over Atom Edge m
  open R

  keyAt : ∀ {Ω Γ} → Val (Frame Ω Γ) → S.Key Γ → Val (Clock Ω)
  keyAt γ q G row = O.Sem.val-key G q (γ G row)

  replies : ∀ {Ω} → Val (Clock Ω) → Ty Ω
  replies q G row = O.Ground.Ticket G (q G row)

  withReply : ∀ {Ω Γ} (γ : Val (Frame Ω Γ)) (q : S.Key Γ) →
    Val (Frame (Extend Ω (replies (keyAt γ q))) (Γ S.▻ S.reply q))
  withReply γ q G row = γ G (fst row) , snd row

  pullResult : ∀ {Θ Ω} → Result Ω → Map Θ Ω → Result Θ
  pullResult A π G row = A G (π G row)

  -- Straight-line sequencing has disappeared. Only a visible instruction,
  -- a source Boolean test, or a return remains. A newly received ticket
  -- extends the register scope, so a later instruction may use it.
  data Focused : (Ω : Scope) → Val (Clock Ω) → Result Ω → Type universe where
    finish : ∀ {Ω x A v} → Register Ω (λ G row → A G row (x G row)) v → Focused Ω x A
    test : ∀ {Ω Γ γ x A} (e : Env Ω Γ γ) → S.Tm Γ (S.bool Γ)
      → Focused Ω x A → Focused Ω x A → Focused Ω x A
    send : ∀ {Ω Γ γ x A} (tag : C.Channel) (e : Env Ω Γ γ) (q : S.Key Γ)
      → S.Tm Γ (S.reply (S.gate x q)) → (r : S.Key (Γ S.▻ S.reply q))
      → Focused (Extend Ω (replies (keyAt γ q))) (keyAt (withReply γ q) r) (pullResult A pop)
      → Focused Ω (keyAt γ x) A
    travel : ∀ {Ω Γ γ x y A} (e : Env Ω Γ γ) → x ≡ y
      → Focused Ω (keyAt γ y) A → Focused Ω (keyAt γ x) A
    yes : ∀ {Ω Γ γ x A} (e : Env Ω Γ γ) (t f : Focused Ω x A)
      → test e (S.bit true) t f ≡ t
    no : ∀ {Ω Γ γ x A} (e : Env Ω Γ γ) (t f : Focused Ω x A)
      → test e (S.bit false) t f ≡ f

  -- A compiler continuation accepts the source term for both values at
  -- the return boundary. It works after any number of lexical replies.
  Kont : ∀ {Ω Γ} → Val (Frame Ω Γ) → S.Ty (S.names Γ) → Result Ω → Type universe
  Kont {Ω} γ b A = ∀ {Θ π} → Extension Ω Θ π
    → {z : Val (Clock Θ)} → Register Θ (Clock Θ) z
    → ∀ {v} → Register Θ (λ G row → O.Sem.El G b (γ G (π G row) , z G row)) v
    → Focused Θ z (pullResult A π)

  lowerᶜ : ∀ {Ω Γ x a A γ} (s : Src.Code Γ x a) → Env Ω Γ γ → Kont γ a A
    → Focused Ω (keyAt γ x) A
  lowerᶜ {x = x} (Src.returnᶜ t) e k = k same (from-key e x) (from-term e t)
  lowerᶜ (Src.inspect b t f) e k = test e b (lowerᶜ t e k) (lowerᶜ f e k)
  lowerᶜ (Src.ask tag q w r s) e k = send tag e q w r
    (lowerᶜ s (local (save e) newest) (λ i z v → k (further (later same) i) z v))
  lowerᶜ (Src.cross y p t) e k = travel e p (lowerᶜ t e k)
  lowerᶜ (Src.letᶜ b t f) e k =
    lowerᶜ t e (λ i z v → lowerᶜ f (local (named (retain i e) z) v)
                           (λ j w a → k (further i j) w a))
  lowerᶜ (Src.yesᶜ t f i) e k = yes e (lowerᶜ t e k) (lowerᶜ f e k) i
  lowerᶜ (Src.noᶜ t f i) e k = no e (lowerᶜ t e k) (lowerᶜ f e k) i

  compile : ∀ {Γ x a} → Src.Code Γ x a →
    Focused (Root Γ) (keyAt idM x) (λ G row z → O.Sem.El G a (row , z))
  compile {Γ} s = lowerᶜ s (entry Γ) (λ _ _ v → finish v)

  module Execute (G : Gnd) where
    module Run = Src.Run G
    module P = Run.L.P

    exec : ∀ {Ω x A} → Focused Ω x A → (row : Ω G) → P.Program (A G row) (x G row)
    exec (finish {v = v} t) row = P.ret (v G row)
    exec (test {γ = γ} e b t f) row with lower (O.Sem.val G b (γ G row))
    ... | true = exec t row
    ... | false = exec f row
    exec (send {γ = γ} tag e q w r s) row = P.call
      (Run.query tag (keyAt γ q G row , O.Sem.val G w (γ G row) , λ v → O.Sem.val-key G r (γ G row , v)))
      (λ v → exec s (row , v))
    exec (travel {γ = γ} e p t) row = P.call
      (Run.travel _ (cong (λ q → keyAt γ q G row) p)) (λ _ → exec t row)
    exec (yes e t f i) row = exec t row
    exec (no e t f i) row = exec f row
