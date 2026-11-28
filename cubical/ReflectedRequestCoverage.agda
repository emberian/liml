{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestCoverage where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRequestSubstitution

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module N = ReflectedRequestSubstitution.For Atom Edge
  open N.S

  -- A source callback has the pulled-back result type inherited from its
  -- caller. Recover the canonical result at its new cut using the same
  -- source equations that emission uses in the opposite direction.
  restore : ∀ {Γ} (q : Key Γ) {x : Key (Γ ▻ reply q)} →
    Cmd (Γ ▻ reply q) x (pull (reply last) (lift-name drop)) →
    Cmd (Γ ▻ reply q) x (reply last)
  restore q k = N.result-cast (cong reply (last-lift drop))
                 (N.result-cast (reply-pull last (lift-name drop)) k)

  -- Evidence is about the original generated HIT, including the β paths.
  -- A certified branch needs evidence only for the arm that can be reached.
  data Covered : ∀ {Γ x} → Cmd Γ x (reply last) → Type ℓ where
    value : ∀ {Γ x} (v : Tm Γ (pull (reply last) (plug x))) → Covered (done v)
    query : ∀ {Γ x} (q : Key Γ) (w : Tm Γ (reply (gate x q)))
      (r : Key (Γ ▻ reply q)) (k : Cmd (Γ ▻ reply q) r (pull (reply last) (lift-name drop))) →
      Covered (restore q k) → Covered (call q w r k)
    take-true : ∀ {Γ x} (b : Tm Γ (bool Γ)) (l r : Cmd Γ x (reply last)) →
      b ≡ bit true → Covered l → Covered (branch b l r)
    take-false : ∀ {Γ x} (b : Tm Γ (bool Γ)) (l r : Cmd Γ x (reply last)) →
      b ≡ bit false → Covered r → Covered (branch b l r)

  read : ∀ {Γ x} {c : Cmd Γ x (reply last)} → Covered c → N.Normal Γ x
  read {x = x} (value v) = N.give (N.cast (cong reply (last-plug x))
                                           (N.cast (reply-pull last (plug x)) v))
  read (query q w r k e) = N.ask q w r (read e)
  read (take-true _ _ _ _ e) = read e
  read (take-false _ _ _ _ e) = read e

  -- This is equality in Cmd itself. A later observer can transport along
  -- this path in a proof-relevant family on suspended commands.
  recover : ∀ {Γ x} {c : Cmd Γ x (reply last)} (e : Covered c) → N.emit (read e) ≡ c
  recover {x = x} (value v) = cong done
    (cong (N.cast (sym outer)) (N.cast-back inner (N.cast outer v)) ∙ N.cast-back outer v)
    where
    outer = reply-pull last (plug x)
    inner = cong reply (last-plug x)
  recover (query q w r k e) = cong (call q w r)
    (cong (λ h → N.result-cast (sym outer) (N.result-cast (sym inner) h)) (recover e)
    ∙ cong (N.result-cast (sym outer)) (N.result-back inner (N.result-cast outer k))
    ∙ N.result-back outer k)
    where
    outer = reply-pull last (lift-name (drop {a = reply q}))
    inner = cong reply (last-lift (drop {a = reply q}))
  recover (take-true b l r p e) =
    recover e ∙ sym (branch-true l r) ∙ cong (λ z → branch z l r) (sym p)
  recover (take-false b l r p e) =
    recover e ∙ sym (branch-false l r) ∙ cong (λ z → branch z l r) (sym p)

  covers-output : ∀ {Γ x} (n : N.Normal Γ x) → Covered (N.emit n)
  covers-output (N.give v) = value _
  covers-output (N.ask q w r k) = query q w r _ (subst Covered (sym opened) (covers-output k))
    where
    outer = reply-pull last (lift-name (drop {a = reply q}))
    inner = cong reply (last-lift (drop {a = reply q}))
    opened = cong (N.result-cast inner)
                  (N.result-back (sym outer) (N.result-cast (sym inner) (N.emit k)))
           ∙ N.result-back (sym inner) (N.emit k)

  Image : ∀ {Γ x} → Cmd Γ x (reply last) → Type ℓ
  Image {Γ} {x} c = Σ[ n ∈ N.Normal Γ x ] (N.emit n ≡ c)

  image : ∀ {Γ x} {c : Cmd Γ x (reply last)} → Covered c → Image c
  image e = read e , recover e

  cover : ∀ {Γ x} {c : Cmd Γ x (reply last)} → Image c → Covered c
  cover (n , p) = subst Covered p (covers-output n)
