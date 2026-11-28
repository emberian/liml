{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeObservationDispatch where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeObservationSource as S
import GenerativeWarrants
import ResidentProtocol as R

module Model {ℓ} (Addr : Type) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module W = GenerativeWarrants.Model K T Answers
  module D = W.D

  Paid = Σ[ k ∈ K ] Σ[ u ∈ T ] Answers k u

  record Installation : Type (ℓ-suc ℓ) where
    field
      CanRead : K → Addr → (k : K) (u : T) → Answers k u → Type ℓ
      observe : (c : K) (a : Addr) (k : K) (u : T) (h : Answers k u) → CanRead c a k u h → Bool

  value : ∀ {Γ} {s : G.Tel Γ} → S.Operand s → (ρ : D.Env Γ) → W.WEnv s ρ → Paid
  value (S.pay k u kd ud) ρ η = D.eval k ρ , D.eval u ρ , W.evalW ud ρ η

  data Command : Type ℓ where
    request : Paid → Command
    read : Addr → Paid → Command

  module Installed (table : Installation) where
    open Installation table
    sig : R.Signature ℓ ℓ ℓ
    R.Signature.World sig = K
    R.Signature.Command sig _ = Command
    R.Signature.Answer sig c (request (k , _)) = Σ T (Answers k)
    R.Signature.Answer sig c (read a (k , u , h)) = CanRead c a k u h
    R.Signature.next sig _ (request (k , _)) _ = k
    R.Signature.next sig c (read _ _) _ = c
    module P = R.Protocol sig

    -- A writeback carries the key-specific evidence selected by the same
    -- decision as the destination. A suspended read stores its actual
    -- subject, installed address and the continuation for every permit.
    execute : S.Instructions Addr Paid → (c : K) → P.Program (λ _ → Paid) c
    execute (S.send p) c = P.ret p
    execute (S.inspect a d yes no) c = P.call (read a d) choose
      where
      k = fst d
      u = fst (snd d)
      h = snd (snd d)
      choose : CanRead c a k u h → P.Program (λ _ → Paid) c
      choose permit with observe c a k u h permit
      ... | true = execute yes c
      ... | false = execute no c

    route : ∀ {Γ} {s : G.Tel Γ} → S.Route Addr s → (ρ : D.Env Γ) → W.WEnv s ρ →
      (c : K) → P.Program (λ _ → Paid) c
    route r ρ η = execute (S.map-operands (λ p → value p ρ η) r)

    -- A substitution must preserve the paid subjects of this tree in the
    -- new cut. That suffices to preserve the entire suspended program,
    -- including the *type* of the permission awaited at every method.
    -- Comparing only the erased key and token cannot supply this premise.
    substitute-route : ∀ {Γ Δ} {s : G.Tel Γ} {t : G.Tel Δ}
      (σ : L.Sub Γ Δ) (fit : Z.SubFit s t σ) (r : S.Route Addr s)
      (ρ : D.Env Γ) (η : W.WEnv s ρ) (δ : D.Env Δ) (ν : W.WEnv t δ)
      (paid : (p : S.Operand s) → value (S.Substitution.operand σ fit p) δ ν ≡ value p ρ η)
      (c : K) → route (S.Substitution.route σ fit r) δ ν c ≡ route r ρ η c
    substitute-route σ fit r ρ η δ ν paid c = cong (λ t → execute t c)
      (S.map-compose (S.Substitution.operand σ fit) (λ p → value p δ ν) r ∙
       (λ i → S.map-operands (λ p → paid p i) r))

    start : ∀ {Γ} {s : G.Tel Γ} → S.Frame Addr s → (ρ : D.Env Γ) → W.WEnv s ρ →
      (c : K) → P.Program (λ _ → Paid) c
    start {s = s} (S.ask p after) ρ η c =
      P.call (request (value p ρ η)) λ { (u , h) →
        route after (D.extend ρ u) (W.extendW {s = s} {A = G.reply (S.Operand.key p)} η h)
          (D.eval (S.Operand.key p) ρ) }

    -- Rule out inspecting a presentation-dependent label. An installed
    -- query sees its address, paid subject, cut, and local capability move
    -- together. A connected receipt permits the same Boolean observation.
    read-path : {c c′ : K} (cut : c ≡ c′) {a a′ : Addr} (method : a ≡ a′)
      {h h′ : Paid} (receipt : h ≡ h′)
      {g : CanRead c a (fst h) (fst (snd h)) (snd (snd h))}
      {g′ : CanRead c′ a′ (fst h′) (fst (snd h′)) (snd (snd h′))}
      (grant : PathP (λ i → CanRead (cut i) (method i) (receipt i .fst)
                              (receipt i .snd .fst) (receipt i .snd .snd)) g g′) →
      observe c a (fst h) (fst (snd h)) (snd (snd h)) g ≡
      observe c′ a′ (fst h′) (fst (snd h′)) (snd (snd h′)) g′
    read-path cut method receipt grant i = observe (cut i) (method i)
      (receipt i .fst) (receipt i .snd .fst) (receipt i .snd .snd) (grant i)

    Scope : ∀ {Γ} → G.Tel Γ → Type ℓ
    Scope {Γ} s = Σ (D.Env Γ) (W.WEnv s)

    -- With a fixed installed interface the entire open program follows
    -- paths in the paid environment and in the current cut.
    frame-path : ∀ {Γ} {s : G.Tel Γ} (f : S.Frame Addr s) {e e′ : Scope s}
      (path : e ≡ e′) {c c′ : K} (cut : c ≡ c′) →
      PathP (λ i → P.Program (λ _ → Paid) (cut i))
        (start f (fst e) (snd e) c) (start f (fst e′) (snd e′) c′)
    frame-path f path cut i = start f (path i .fst) (path i .snd) (cut i)
