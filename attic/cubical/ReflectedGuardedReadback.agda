{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedGuardedReadback where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_; fiber; equiv-proof)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
import ReflectedGuardedCommand
import ReflectedGuardedModel
import ReflectedGuardedEmission
import ReflectedPayloadNormalization

module For {ℓ} (Name : Type ℓ) (Edge : Name → Name → Type ℓ) where
  module E = ReflectedGuardedCommand.For Name Edge
  module G = E.G
  module K = ReflectedPayloadNormalization.For Name Edge
  open G.O.S hiding (assemble)

  Frame : ∀ {Γ} → Key Γ → Key Γ → Type ℓ
  Frame {Γ} x q = Σ[ w ∈ Tm Γ (reply (gate x q)) ]
    Σ[ r ∈ Key (Γ ▻ reply q) ] E.Tree (Γ ▻ reply q) r

  assemble : ∀ {Γ x q} → Frame {Γ} x q → E.Tree Γ x
  assemble {q = q} f = E.issue q (fst f) (fst (snd f)) (snd (snd f))

  data Expr : (Γ : Con) → Key Γ → Type ℓ where
    saved : ∀ {Γ x} → E.Command Γ x (reply last) → Expr Γ x
    return′ : ∀ {Γ x} → K.Payload Γ x → Expr Γ x
    await : ∀ {Γ x} (q : Key Γ) → K.Payload Γ (gate x q) →
      (r : Key (Γ ▻ reply q)) → Expr (Γ ▻ reply q) r → Expr Γ x
    changed : ∀ {Γ x} (q t : Key Γ) → q ≡ t → K.Payload Γ (gate x q) →
      (r : Key (Γ ▻ reply q)) → Expr (Γ ▻ reply q) r → Expr Γ x
    branch′ : ∀ {Γ x} → G.Formula Γ → Expr Γ x → Expr Γ x → Expr Γ x
    close : ∀ {Γ Δ x} → Expr Γ x → (σ : Sub Δ Γ) → Expr Δ (at x σ)

  existing : ∀ {Γ x} → Cmd Γ x (reply last) → Expr Γ x
  existing c = saved (E.include c)

  read : ∀ {Γ x} → Expr Γ x → E.Tree Γ x
  read (saved c) = E.readAt refl c
  read (return′ v) = E.give (K.emit (K.normal v))
  read (await q w r k) = E.issue q (K.emit (K.normal w)) r (read k)
  read {x = x} (changed q t p w r k) =
    assemble (subst (Frame x) p (K.emit (K.normal w) , r , read k))
  read (branch′ b l r) = E.select b (read l) (read r)
  read (close c σ) = E.reindex (read c) σ

  emit : ∀ {Γ x} → E.Tree Γ x → E.Command Γ x (reply last)
  emit = E.emitAt (reply last) refl

  quoteNF : ∀ {Γ x} → E.Tree Γ x → Expr Γ x
  quoteNF n = saved (emit n)

  stable : ∀ {Γ x} (n : E.Tree Γ x) → read (quoteNF n) ≡ n
  stable = E.stable (reply last) refl

  normalize : ∀ {Γ x} → Expr Γ x → Expr Γ x
  normalize c = quoteNF (read c)

  idempotent : ∀ {Γ x} (c : Expr Γ x) → normalize (normalize c) ≡ normalize c
  idempotent c = cong quoteNF (stable (read c))

  -- The command endpoint is fixed, while the emitted tree comes with
  -- its path to that endpoint. This joint certificate is contractible.
  -- Neither its tree projection nor its path component is truncated.
  representation : ∀ {Γ x} → E.Tree Γ x ≃ E.Command Γ x (reply last)
  representation = isoToEquiv (iso emit (E.readAt refl) (E.recover refl) stable)

  unique-representation : ∀ {Γ x} (c : E.Command Γ x (reply last)) →
    isContr (fiber emit c)
  unique-representation c = snd representation .equiv-proof c

  module At {m} (ground : G.O.Ground m) where
    module V = ReflectedGuardedModel.For Name Edge ground
    module M = V.M
    module P = M.P
    module B = V.B
    open G.O.Ground ground using (World; Ticket; policy)

    Packet : World → World → Type m
    Packet x q = Σ[ w ∈ Ticket (policy x q) ]
      Σ[ route ∈ (Ticket q → World) ] ((v : Ticket q) → P.Program Ticket (route v))

    send : ∀ {x q} → Packet x q → P.Program Ticket x
    send {q = q} f = P.call (q , fst f , fst (snd f)) (snd (snd f))

    at-packet : ∀ {Γ x q} → Frame {Γ} x q → (γ : M.Env Γ) →
      Packet (M.val-key x γ) (M.val-key q γ)
    at-packet (w , r , k) γ = M.val w γ , (λ v → M.val-key r (γ , v)) , (λ v → V.eval k (γ , v))

    move-packet : ∀ {Γ x q t} (p : q ≡ t) (f : Frame {Γ} x q) (γ : M.Env Γ) →
      at-packet (subst (Frame x) p f) γ ≡
        subst (Packet (M.val-key x γ)) (cong (λ z → M.val-key z γ) p) (at-packet f γ)
    move-packet {x = x} p f γ = sym (fromPathP
      {A = λ i → Packet (M.val-key x γ) (M.val-key (p i) γ)}
      (λ i → at-packet (subst-filler (Frame x) p f i) γ))

    run : ∀ {Γ x} → Expr Γ x → (γ : M.Env Γ) → P.Program Ticket (M.val-key x γ)
    run (saved c) γ = V.exec c γ
    run (return′ v) γ = P.ret (M.val (K.term v) γ)
    run (await q w r k) γ = P.call (M.val-key q γ , M.val (K.term w) γ , λ v → M.val-key r (γ , v))
                                   (λ v → run k (γ , v))
    run {x = x} (changed q t p w r k) γ =
      send (subst (Packet (M.val-key x γ)) (cong (λ z → M.val-key z γ) p)
        (M.val (K.term w) γ , (λ v → M.val-key r (γ , v)) , (λ v → run k (γ , v))))
    run (branch′ b l r) γ = G.choose (B.truth b γ) (run l γ) (run r γ)
    run (close c σ) γ = run c (M.env σ γ)

    module Emission = ReflectedGuardedEmission.For Name Edge ground
    agrees : ∀ {Γ x} (c : Expr Γ x) (γ : M.Env Γ) → V.eval (read c) γ ≡ run c γ
    agrees (saved c) γ = sym (Emission.emitted (E.readAt refl c) γ)
                       ∙ cong (λ z → V.exec z γ) (E.recover refl c)
    agrees (return′ v) γ = cong (λ t → P.ret (M.val t γ)) (sym (K.sound v))
    agrees (await q w r k) γ i = P.call
      (M.val-key q γ , M.val (K.sound w (~ i)) γ , λ v → M.val-key r (γ , v)) (λ v → agrees k (γ , v) i)
    agrees {x = x} (changed q t p w r k) γ = cong send
      (move-packet p (K.emit (K.normal w) , r , read k) γ
       ∙ cong (subst (Packet (M.val-key x γ)) (cong (λ z → M.val-key z γ) p))
         (λ i → M.val (K.sound w (~ i)) γ , (λ v → M.val-key r (γ , v)) , (λ v → agrees k (γ , v) i)))
    agrees (branch′ b l r) γ = V.select-correct b (read l) (read r) γ
                             ∙ (λ i → G.choose (B.truth b γ) (agrees l γ i) (agrees r γ i))
    agrees (close c σ) γ = V.natural (read c) σ γ ∙ agrees c (M.env σ γ)

    compile-correct : ∀ {Γ Δ x} (e : Expr Γ x) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      V.exec (emit (read (close e σ))) δ ≡ run e (M.env σ δ)
    compile-correct e σ δ = Emission.emitted (read (close e σ)) δ ∙ agrees (close e σ) δ

    old-open-guards : ∀ {Γ Δ x} (c : Cmd Γ x (reply last)) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      V.exec (emit (read (close (existing c) σ))) δ ≡ M.execute c (M.env σ δ)
    old-open-guards c σ δ = compile-correct (existing c) σ δ ∙ V.old-correct c (M.env σ δ)
