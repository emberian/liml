{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestSubstitution where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Transport using (subst⁻Subst)
import ReflectedCalculus

-- The result at each cut is its reply type. Pure terms, computed keys and
-- successor routes come from the full reflected language.
module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge
  open S

  -- Cast at the source boundary and expose the path through the cast. Its
  -- particular proof matters in a model with a nonconstant ticket family.
  abstract
    cast : ∀ {Γ} {a b : Ty Γ} → a ≡ b → Tm Γ a → Tm Γ b
    cast {Γ} = subst (Tm Γ)

    casting : ∀ {Γ} {a b : Ty Γ} (p : a ≡ b) (v : Tm Γ a) →
      PathP (λ i → Tm Γ (p i)) v (cast p v)
    casting {Γ} = subst-filler (Tm Γ)

    cast-back : ∀ {Γ} {a b : Ty Γ} (p : a ≡ b) (v : Tm Γ a) →
      cast (sym p) (cast p v) ≡ v
    cast-back {Γ} = subst⁻Subst (Tm Γ)

  -- A request substitution keeps the binder in the source language.
  -- The newest variable below q[σ] inhabits precisely the type demanded
  -- by pairing with σ ∘ drop once the typed pullback square is supplied.
  below : ∀ {Γ Δ} (q : Key Γ) (σ : Sub Δ Γ) →
    Sub (Δ ▻ reply (at q σ)) (Γ ▻ reply q)
  below q σ = pair-sub (comp σ drop) (cast (ty-comp (reply q) σ drop) (cast square var))
    where
    square = cong (λ a → pull a (drop {a = reply (at q σ)})) (sym (reply-pull q σ))


  ticket : ∀ {Γ Δ} (q : Key Γ) (σ : Sub Δ Γ) →
    Tm Γ (reply q) → Tm Δ (reply (at q σ))
  ticket q σ v = cast (reply-pull q σ) (inst v σ)

  permit : ∀ {Γ Δ} (x q : Key Γ) (σ : Sub Δ Γ) →
    Tm Γ (reply (gate x q)) → Tm Δ (reply (gate (at x σ) (at q σ)))
  permit x q σ w = cast (cong reply (gate-pull x q σ)) (ticket (gate x q) σ w)

  data Normal (Γ : Con) (x : Key Γ) : Type ℓ where
    give : Tm Γ (reply x) → Normal Γ x
    ask : (q : Key Γ) → Tm Γ (reply (gate x q)) →
      (r : Key (Γ ▻ reply q)) → Normal (Γ ▻ reply q) r → Normal Γ x

  reindex : ∀ {Γ Δ x} → Normal Γ x → (σ : Sub Δ Γ) → Normal Δ (at x σ)
  reindex {x = x} (give v) σ = give (ticket x σ v)
  reindex {x = x} (ask q w r k) σ =
    ask (at q σ) (permit x q σ w) (at r (below q σ)) (reindex k (below q σ))

  abstract
    result-cast : ∀ {Γ x} {a b : Ty (names Γ)} → a ≡ b → Cmd Γ x a → Cmd Γ x b
    result-cast {Γ} {x} = subst (Cmd Γ x)

    result-casting : ∀ {Γ x} {a b : Ty (names Γ)} (p : a ≡ b) (c : Cmd Γ x a) →
      PathP (λ i → Cmd Γ x (p i)) c (result-cast p c)
    result-casting {Γ} {x} = subst-filler (Cmd Γ x)

    result-back : ∀ {Γ x} {a b : Ty (names Γ)} (p : a ≡ b) (c : Cmd Γ x a) →
      result-cast (sym p) (result-cast p c) ≡ c
    result-back {Γ} {x} = subst⁻Subst (Cmd Γ x)

  -- Change the result type one source equation at a time. These four
  -- structural equations are constant under interpretation. A conversion
  -- of q itself need not be constant.
  emit : ∀ {Γ x} → Normal Γ x → Cmd Γ x (reply last)
  emit {x = x} (give v) = done
    (cast (sym (reply-pull last (plug x))) (cast (cong reply (sym (last-plug x))) v))
  emit (ask q w r k) = call q w r
    (result-cast (sym (reply-pull last (lift-name drop)))
      (result-cast (cong reply (sym (last-lift drop))) (emit k)))

  Frame : ∀ {Γ} → Key Γ → Key Γ → Type ℓ
  Frame {Γ} x q = Σ[ w ∈ Tm Γ (reply (gate x q)) ]
                  Σ[ r ∈ Key (Γ ▻ reply q) ] Normal (Γ ▻ reply q) r

  issue : ∀ {Γ x q} → Frame {Γ} x q → Normal Γ x
  issue {q = q} f = ask q (fst f) (fst (snd f)) (snd (snd f))

  head : ∀ {Γ x} → Normal Γ x → Key Γ
  head {x = x} (give _) = x
  head (ask q _ _ _) = q

  -- The clock remains a path in the observable head. In particular a
  -- nontrivial loop is not flattened to the identity during reindexing.
  lineage : ∀ {Γ Δ x q t} (p : q ≡ t) (f : Frame {Γ} x q) (σ : Sub Δ Γ) →
    cong (λ z → head (reindex z σ)) (λ i → issue (subst-filler (Frame x) p f i))
      ≡ cong (λ z → at z σ) p
  lineage p f σ = refl
