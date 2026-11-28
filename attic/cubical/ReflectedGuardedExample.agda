{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedExample where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
import ReflectedGuardedReadback

module C = ReflectedGuardedReadback.For Unit (λ _ _ → Unit)
module E = C.E
module G = C.G
module N = E.N
module K = C.K
open G.O.S

ground : G.O.Ground ℓ-zero
ground = record { World = Unit ; Ticket = λ _ → Bool ; policy = λ _ _ → tt
                ; point = λ _ → tt ; edge = λ _ _ _ → refl }
module R = C.At ground
module M = R.M
module V = R.V

base : Key empty
base = atom tt
Δ = empty ▻ reply (gate base base)
x₀ = at base (drop {a = reply (gate base base)})
w₀ : Tm Δ (reply (gate x₀ x₀))
w₀ = N.cast (cong reply (gate-pull base base drop))
             (N.cast (reply-pull (gate base base) drop) var)
Γ = Δ ▻ bool Δ
x = at x₀ (drop {a = bool Δ})
w = N.permit x₀ x₀ (drop {a = bool Δ}) w₀

after : ∀ {Θ} (q : Key Θ) → Key (Θ ▻ reply q)
after q = at q drop
new-ticket : ∀ {Θ} (q : Key Θ) → Tm (Θ ▻ reply q) (reply (after q))
new-ticket q = N.cast (reply-pull q drop) var

-- Reopen the boolean under an actual reply binder. Its source type is
-- pull (bool Δ) drop; the countermodel separates that from bool Γ.
needs-second : G.Formula (Γ ▻ reply x)
needs-second = G.if′ (G.atom (G.rebase G.variable-test drop)) (G.lit false) (G.lit true)

-- True returns the first reply. False admits one more request and returns
-- its reply instead. The exposed identity substitutions around both
-- return expressions and the initial warrant are eliminated by readback.
source : C.Expr Γ x
source = C.await x (K.identity-inst (K.embed w)) (after x)
  (C.branch′ needs-second
    (C.await (after x) (K.embed (N.permit x x drop w)) (after (after x))
      (C.return′ (K.identity-inst (K.embed (new-ticket (after x))))))
    (C.return′ (K.identity-inst (K.embed (new-ticket x)))))

install : Bool → Sub Δ Γ
install b = pair-sub ident (N.cast (sym (ty-id (bool Δ))) (bit b))

δ : M.Env Δ
δ = tt* , true

read-installed : (b : Bool) → M.env (install b) δ ≡ (δ , lift b)
read-installed b i = δ , V.V.cast-value (sym (ty-id (bool Δ))) (bit b) δ (~ i)

count : ∀ {cut} → M.P.Program (G.O.Ground.Ticket ground) cut → ℕ
count (M.P.ret _) = 0
count (M.P.call _ k) = suc (count (k false))

one-or-two : (b : Bool) → count (V.eval (C.read (C.close source (install b))) δ) ≡ G.choose b 1 2
one-or-two b = cong count (V.natural (C.read source) (install b) δ)
  ∙ cong (λ γ → count (V.eval (C.read source) γ)) (read-installed b) ∙ counts b
  where
  counts : (b : Bool) → count (V.eval (C.read source) (δ , lift b)) ≡ G.choose b 1 2
  counts true = refl
  counts false = refl

-- Feed false to the first question and true to every subsequent one.
-- Returning different replies tests the continuation and its pure payload
-- in addition to the number of questions asked.
feed : ∀ {cut} → M.P.Program (G.O.Ground.Ticket ground) cut → Bool → Bool
feed (M.P.ret z) b = z
feed (M.P.call o k) b = feed (k b) true

private
  echoed : ∀ {Θ} (q : Key Θ) (γ : M.Env Θ) (v : Bool) →
    M.val (new-ticket q) (γ , v) ≡ v
  echoed q γ v = sym (V.V.cast-value (reply-pull q drop) var (γ , v))

  selected-reply : (b : Bool) →
    feed (V.eval (C.read source) (δ , lift b)) false ≡ G.choose b false true
  selected-reply true = echoed x (δ , lift true) false
  selected-reply false = echoed (after x) ((δ , lift false) , false) true

compiled : (b : Bool) → M.P.Program (G.O.Ground.Ticket ground) tt
compiled b = V.exec (C.emit (C.read (C.close source (install b)))) δ

compiled-count : (b : Bool) → count (compiled b) ≡ G.choose b 1 2
compiled-count b = cong count (R.Emission.emitted (C.read (C.close source (install b))) δ) ∙ one-or-two b

compiled-reply : (b : Bool) → feed (compiled b) false ≡ G.choose b false true
compiled-reply b = cong (λ t → feed t false)
  (R.Emission.emitted (C.read (C.close source (install b))) δ ∙ V.natural (C.read source) (install b) δ)
  ∙ cong (λ γ → feed (V.eval (C.read source) γ) false) (read-installed b) ∙ selected-reply b
