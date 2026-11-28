{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedRequestComputability where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
import ReflectedRequestCoverage
import ReflectedRequestReadback
import ReflectedRequestNaturality
import ReflectedRelationBase

module For {ℓ m} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
  (G : ReflectedRelationBase.Over.Ground Atom Edge m) where
  module C = ReflectedRequestReadback.For Atom Edge
  module N = C.N
  module V = ReflectedRequestNaturality.For Atom Edge G
  module M = V.M
  module P = M.P
  open N.S
  open V.O.Ground G using (World; Ticket; policy)

  Packet : World → World → Type m
  Packet x q = Σ[ w ∈ Ticket (policy x q) ]
    Σ[ route ∈ (Ticket q → World) ] ((v : Ticket q) → P.Program Ticket (route v))

  emit-packet : ∀ {x q} → Packet x q → P.Program Ticket x
  emit-packet {q = q} f = P.call (q , fst f , fst (snd f)) (snd (snd f))

  at-packet : ∀ {Γ x q} → N.Frame {Γ} x q → (γ : M.Env Γ) →
    Packet (M.val-key x γ) (M.val-key q γ)
  at-packet (w , r , k) γ = M.val w γ , (λ v → M.val-key r (γ , v)) , (λ v → V.eval k (γ , v))

  changed : ∀ {Γ x q t} (p : q ≡ t) (f : N.Frame {Γ} x q) (γ : M.Env Γ) →
    at-packet (subst (N.Frame x) p f) γ ≡
      subst (Packet (M.val-key x γ)) (cong (λ k → M.val-key k γ) p) (at-packet f γ)
  changed {x = x} p f γ = sym (fromPathP
    {A = λ i → Packet (M.val-key x γ) (M.val-key (p i) γ)}
    (λ i → at-packet (subst-filler (N.Frame x) p f i) γ))

  -- Interpret suspensions as environment actions and changed packets
  -- as transport in the SEMANTIC packet family. Neither calls readback.
  run : ∀ {Γ x} → C.Expr Γ x → (γ : M.Env Γ) → P.Program Ticket (M.val-key x γ)
  run (C.finish v) γ = P.ret (M.val v γ)
  run (C.await q w r k) γ =
    P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → run k (γ , v))
  run {x = x} (C.change q t p w r k) γ = emit-packet
    (subst (Packet (M.val-key x γ)) (cong (λ z → M.val-key z γ) p)
      (M.val w γ , (λ v → M.val-key r (γ , v)) , (λ v → run k (γ , v))))
  run (C.close c σ) γ = run c (M.env σ γ)
  run (C.decide flag b cert l r) γ = C.pick (lower (M.val flag γ)) (run l γ) (run r γ)

  agrees : ∀ {Γ x} (c : C.Expr Γ x) (γ : M.Env Γ) → V.eval (C.readback c) γ ≡ run c γ
  agrees (C.finish v) γ = refl
  agrees (C.await q w r k) γ i =
    P.call (M.val-key q γ , M.val w γ , λ v → M.val-key r (γ , v)) (λ v → agrees k (γ , v) i)
  agrees {x = x} (C.change q t p w r k) γ =
    cong emit-packet
      (changed p (w , r , C.readback k) γ ∙
       cong (subst (Packet (M.val-key x γ)) (cong (λ z → M.val-key z γ) p))
         (λ i → M.val w γ , (λ v → M.val-key r (γ , v)) , (λ v → agrees k (γ , v) i)))
  agrees (C.close c σ) γ = V.natural (C.readback c) σ γ ∙ agrees c (M.env σ γ)
  agrees (C.decide flag true cert l r) γ = agrees l γ ∙ sym (cong
    (λ b → C.pick b (run l γ) (run r γ)) (cong (λ t → lower (M.val t γ)) cert))
  agrees (C.decide flag false cert l r) γ = agrees r γ ∙ sym (cong
    (λ b → C.pick b (run l γ) (run r γ)) (cong (λ t → lower (M.val t γ)) cert))

  -- A displayed witness supplies a normal term that works under every
  -- syntactic substitution in this model. It is indexed by the source
  -- expression, so substitution of the source has a typed image.
  Computes : ∀ {Γ x} → C.Expr Γ x → N.Normal Γ x → Type (ℓ-max ℓ m)
  Computes {Γ} c n = ∀ {Δ} (σ : Sub Δ Γ) (δ : M.Env Δ) →
    M.execute (N.emit (N.reindex n σ)) δ ≡ run c (M.env σ δ)

  fundamental : ∀ {Γ x} (c : C.Expr Γ x) → Computes c (C.readback c)
  fundamental c σ δ = V.emitted (N.reindex (C.readback c) σ) δ
                   ∙ V.natural (C.readback c) σ δ ∙ agrees c (M.env σ δ)

  -- No compositionality equation for 'below' is assumed in syntax. This
  -- compares actual executions after two substitutions with a single
  -- composite; it holds for every displayed witness, not only readback.
  substitute : ∀ {Γ Δ x} {c : C.Expr Γ x} {n : N.Normal Γ x} → Computes c n →
    (σ : Sub Δ Γ) → Computes (C.close c σ) (N.reindex n σ)
  substitute {n = n} proof σ τ θ =
      V.emitted (N.reindex (N.reindex n σ) τ) θ
    ∙ V.natural (N.reindex n σ) τ θ ∙ V.natural n σ (M.env τ θ)
    ∙ sym (V.natural n (comp σ τ) θ) ∙ sym (V.emitted (N.reindex n (comp σ τ)) θ)
    ∙ proof (comp σ τ) θ

  source-adequacy : ∀ {Γ x} (c : C.Expr Γ x) (γ : M.Env Γ) →
    M.execute (N.emit (C.readback c)) γ ≡ run c γ
  source-adequacy c γ = V.emitted (C.readback c) γ ∙ agrees c γ

  first : ∀ {x} → P.Program Ticket x → World
  first {x} (P.ret _) = x
  first (P.call q _) = fst q

  -- This observes the ordinary emitted command in the standard interpreter.
  -- Applying substitution before observing a conversion keeps its key
  -- path, even when q and t are the same key.
  observed-path : ∀ {Γ Δ x q t} (p : q ≡ t) (f : N.Frame {Γ} x q)
    (σ : Sub Δ Γ) (δ : M.Env Δ) →
    (λ i → first (M.execute (N.emit (N.reindex
      (N.issue (subst-filler (N.Frame x) p f i)) σ)) δ))
    ≡ cong (λ z → M.val-key z (M.env σ δ)) p
  observed-path p f σ δ = refl

  module Raw = ReflectedRequestCoverage.For Atom Edge

  pull-command : ∀ {Γ Δ x} {c : Cmd Γ x (reply last)} → Raw.Covered c →
    (σ : Sub Δ Γ) → Cmd Δ (at x σ) (reply last)
  pull-command e σ = N.emit (N.reindex (Raw.read e) σ)

  pull-covered : ∀ {Γ Δ x} {c : Cmd Γ x (reply last)} (e : Raw.Covered c) (σ : Sub Δ Γ) →
    Raw.Covered (pull-command e σ)
  pull-covered e σ = Raw.covers-output (N.reindex (Raw.read e) σ)

  -- The comparison refers to the original raw term, even if the branch
  -- certificate came from a path through the higher syntax.
  pull-adequate : ∀ {Γ Δ x} {c : Cmd Γ x (reply last)} (e : Raw.Covered c)
    (σ : Sub Δ Γ) (δ : M.Env Δ) → M.execute (pull-command e σ) δ ≡ M.execute c (M.env σ δ)
  pull-adequate e σ δ = V.emitted (N.reindex (Raw.read e) σ) δ
                      ∙ V.natural (Raw.read e) σ δ ∙ sym (V.emitted (Raw.read e) (M.env σ δ))
                      ∙ cong (λ t → M.execute t (M.env σ δ)) (Raw.recover e)

  pull-composes : ∀ {Γ Δ Θ x} {c : Cmd Γ x (reply last)} (e : Raw.Covered c)
    (σ : Sub Δ Γ) (τ : Sub Θ Δ) (θ : M.Env Θ) →
    M.execute (pull-command (pull-covered e σ) τ) θ ≡ M.execute (pull-command e (comp σ τ)) θ
  pull-composes e σ τ θ = pull-adequate (pull-covered e σ) τ θ
                        ∙ pull-adequate e σ (M.env τ θ) ∙ sym (pull-adequate e (comp σ τ) θ)
