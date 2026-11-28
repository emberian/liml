{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxReflected where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Foundations.Equiv using (_≃_)
import ReflectedCalculus
import ReflectedRelationBase as B
import ResidentProtocol as RP
import ConversionSyntax

data Channel : Type where
  instrument editor : Channel

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = B.Over Atom Edge
  open O.S

  -- All executable branches below are object syntax. In a let, the new
  -- lexical frame contains the reached cut, then the returned value at
  -- its dependent type. Old variables are retained in order.
  back : ∀ {Γ} (a : Ty (names Γ)) → Sub (names Γ ▻ a) Γ
  back a = comp drop-name drop

  data Code (Γ : Con) (x : Key Γ) (a : Ty (names Γ)) : Type ℓ where
    returnᶜ : Tm Γ (pull a (plug x)) → Code Γ x a
    inspect : Tm Γ (bool Γ) → Code Γ x a → Code Γ x a → Code Γ x a
    ask : (channel : Channel) (q : Key Γ) → Tm Γ (reply (gate x q))
      → (r : Key (Γ ▻ reply q))
      → Code (Γ ▻ reply q) r (pull a (lift-name drop)) → Code Γ x a
    cross : (y : Key Γ) → x ≡ y → Code Γ y a → Code Γ x a
    letᶜ : (b : Ty (names Γ)) → Code Γ x b
      → Code (names Γ ▻ b) (at last drop) (pull a (lift-name (back b))) → Code Γ x a
    yesᶜ : (t e : Code Γ x a) → inspect (bit true) t e ≡ t
    noᶜ : (t e : Code Γ x a) → inspect (bit false) t e ≡ e

  old : ∀ {Γ x a} → Cmd Γ x a → Code Γ x a
  old (done t) = returnᶜ t
  old (branch b t e) = inspect b (old t) (old e)
  old (call q w r k) = ask instrument q w r (old k)
  old (branch-true t e i) = yesᶜ (old t) (old e) i
  old (branch-false t e i) = noᶜ (old t) (old e) i

  module Run {m} (G : O.Ground m) where
    module M = O.Sem G
    open O.Ground G using (World; Ticket)

    data Op (x : World) : Type m where
      query : Channel → M.P.Command x → Op x
      travel : (y : World) → x ≡ y → Op x

    Response : (x : World) → Op x → Type m
    Response x (query tag o) = M.P.Answer x o
    Response x (travel _ _) = Unit*

    advance : (x : World) (o : Op x) → Response x o → World
    advance x (query _ o) = M.P.next x o
    advance _ (travel y _) = λ _ → y

    signature : RP.Signature m m m
    signature = record { World = World ; Command = Op ; Answer = Response ; next = advance }
    module L = ConversionSyntax.Language signature

    code : ∀ {Γ x a} → Code Γ x a → (γ : M.Env Γ)
      → L.Script (λ w → M.El a (γ , w)) (M.val-key x γ)
    code (returnᶜ t) γ = L.pure (M.val t γ)
    code (inspect b t e) γ with lower (M.val b γ)
    ... | true = code t γ
    ... | false = code e γ
    code (ask tag q w r k) γ = L.request
      (query tag (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)))
      (λ v → code k (γ , v))
    code (cross y p k) γ = L.request (travel _ (cong (λ z → M.val-key z γ) p)) (λ _ → code k γ)
    code (letᶜ b s k) γ = L.seq (code s γ) (λ z v → code k ((γ , z) , v))
    code (yesᶜ t e i) γ = code t γ
    code (noᶜ t e i) γ = code e γ

    run : ∀ {Γ x a} → Code Γ x a → (γ : M.Env Γ)
      → L.P.Program (λ w → M.El a (γ , w)) (M.val-key x γ)
    run s γ = L.normal (code s γ)

    -- Faithful extension at the existing primitive request interface.
    existing : ∀ {A : World → Type m} {x} → M.P.Program A x → L.P.Program A x
    existing (M.P.ret a) = L.P.ret a
    existing (M.P.call o k) = L.P.call (query instrument o) (λ v → existing (k v))

    old-action : ∀ {Γ x a} (c : Cmd Γ x a) (γ : M.Env Γ) → run (old c) γ ≡ existing (M.execute c γ)
    old-action (done _) γ = refl
    old-action (branch b t e) γ with lower (M.val b γ)
    ... | true = old-action t γ
    ... | false = old-action e γ
    old-action (call q w r k) γ i = L.P.call (query instrument
      (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v))) (λ v → old-action k (γ , v) i)
    old-action (branch-true t e i) γ = old-action t γ
    old-action (branch-false t e i) γ = old-action e γ

    split-let : ∀ {Γ x a} (b : Ty (names Γ)) (s : Code Γ x b)
      (k : Code (names Γ ▻ b) (at last drop) (pull a (lift-name (back b)))) (γ : M.Env Γ)
      → L.P.Play (run (letᶜ b s k) γ) ≃
        (Σ[ ρ ∈ L.P.Play (run s γ) ] L.P.Play (run k ((γ , L.P.end (run s γ) ρ) , L.P.value (run s γ) ρ)))
    split-let b s k γ = L.P.sequence-equiv _ (run s γ)
