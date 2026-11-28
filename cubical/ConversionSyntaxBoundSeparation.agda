{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBoundSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma.Properties using (Σ-contractSnd)
open import Cubical.Data.Bool.Base using (false)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-suc; suc-≤-suc; ≤<-trans; <-asym)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.S1.Base as Circle
import ReflectedRelationBase
import ConversionSyntax
import ResidentProtocol
import ConversionSyntaxBound as B
import ConversionSyntaxReflected as C

module K = C.Source Unit (λ _ _ → Unit) using (Code; returnᶜ; ask; cross)
module O = ReflectedRelationBase.Over Unit (λ _ _ → Unit)
module S = O.S using (Key; empty; atom; _▻_; reply; gate; at; drop; Ty; names; bool; pull; lift-name; inst; bit; plug; equate; Tm; Con; Sub; reply-pull; gate-pull; var)

-- Each reflected atom denotes the base cut. Its named self-edge denotes
-- a single positive turn, and the reply to an authorized query is a Nat.
clock : O.Ground ℓ-zero
clock = record { World = Circle.S¹ ; Ticket = λ _ → ℕ ; policy = λ _ _ → Circle.base
               ; point = λ _ → Circle.base ; edge = λ _ _ _ → Circle.loop }

module R = C.Source.Run Unit (λ _ _ → Unit) clock using (Op; query; travel; signature; run)
module M = O.Sem clock using (Env; El; val)
module L = ConversionSyntax.Language R.signature using (Script; pure; request; normal)
module P = ResidentProtocol.Protocol R.signature using (Program; Play; ret; call; end; value)
module Bound = B.Source Unit (λ _ _ → Unit) ℓ-zero using (all-receipts)

origin : S.Key S.empty
origin = S.atom tt
Γ = S.empty S.▻ S.reply (S.gate origin origin)
initial : M.Env Γ
initial = tt* , 0
start : S.Key Γ
start = S.at origin S.drop
result : S.Ty (S.names Γ)
result = S.bool _
Output : Circle.S¹ → Type₀
Output x = M.El result (initial , x)
module N = B.Source.Length Unit (λ _ _ → Unit) ℓ-zero clock result initial using (count)

request : R.Op Circle.base
request = R.query C.instrument (Circle.base , snd initial , λ _ → Circle.base)

-- This is an inductive relative script. The first actual reply selects a
-- finite continuation whose individual clock operations survive normal form.
turns : ℕ → L.Script Output Circle.base
turns zero = L.pure (lift false)
turns (suc n) = L.request (R.travel Circle.base Circle.loop) (λ _ → turns n)

work : (ℕ → ℕ) → L.Script Output Circle.base
work latency = L.request request (λ v → turns (latency v))

server : L.Script Output Circle.base
server = work (λ v → v)

-- Every fixed number of turns is expressible with the reflected self-edge.
-- The first query can also be written in source using the archived warrant.
nextKey : S.Key (Γ S.▻ S.reply start)
nextKey = S.atom tt
Δ = Γ S.▻ S.reply start
nextResult : S.Ty (S.names Δ)
nextResult = S.pull result (S.lift-name S.drop)

finite : ℕ → K.Code Δ nextKey nextResult
finite zero = K.returnᶜ (S.inst (S.inst (S.bit false) (S.lift-name S.drop)) (S.plug nextKey))
finite (suc n) = K.cross nextKey (S.equate tt tt tt) (finite n)

finite-runs : (n v : ℕ) → R.run (finite n) (initial , v) ≡ L.normal (turns n)
finite-runs zero v = refl
finite-runs (suc n) v i = P.call (R.travel Circle.base Circle.loop) (λ _ → finite-runs n v i)

private
  -- Keep the key conversion generic while transporting the value. A cut
  -- can redistribute the gate yet its originally stored warrant is read.
  module Reindex {Ξ : S.Con} (q : S.Key Ξ) {Ω : S.Con} (σ : S.Sub Ω Ξ)
                 (u : S.Tm Ω (S.pull (S.reply (S.gate q q)) σ)) where
    p = S.reply-pull (S.gate q q) σ
    t = subst (S.Tm Ω) p u
    q′ = cong S.reply (S.gate-pull q q σ)

    abstract
      grant : S.Tm Ω (S.reply (S.gate (S.at q σ) (S.at q σ)))
      grant = subst (S.Tm Ω) q′ t

      read : (γ : M.Env Ω) → M.val grant γ ≡ M.val u γ
      read γ = sym ((λ i → M.val (subst-filler (S.Tm Ω) p u i) γ) ∙
                    (λ i → M.val (subst-filler (S.Tm Ω) q′ t i) γ))

  module Saved = Reindex origin {Ω = Γ} S.drop S.var

fixed : ℕ → K.Code Γ start result
fixed n = K.ask C.instrument start Saved.grant nextKey (finite n)

fixed-realizes : (n : ℕ) → R.run (fixed n) initial ≡ L.normal (work (λ _ → n))
fixed-realizes n i =
  P.call (R.query C.instrument (Circle.base , Saved.read initial i , λ _ → Circle.base)) (λ v → finite-runs n v i)

-- A weak observer counts clock operations and forgets their paths, the
-- instrument/editor channel, every numeric reply, and the result.
travel-count : ∀ {x} (p : P.Program Output x) → P.Play p → ℕ
travel-count (P.ret _) _ = 0
travel-count (P.call (R.query _ _) k) (v , ρ) = travel-count (k v) ρ
travel-count (P.call (R.travel _ _) k) (v , ρ) = suc (travel-count (k v) ρ)

count≤length : ∀ {x} (p : P.Program Output x) (ρ : P.Play p) → travel-count p ρ ≤ N.count p ρ
count≤length (P.ret _) _ = ≤-refl
count≤length (P.call (R.query _ _) k) (v , ρ) = ≤-suc (count≤length (k v) ρ)
count≤length (P.call (R.travel _ _) k) (v , ρ) = suc-≤-suc (count≤length (k v) ρ)

finish : (n : ℕ) → P.Play (L.normal (turns n))
finish zero = tt*
finish (suc n) = tt* , finish n

private
  unique-finish : (n : ℕ) (ρ : P.Play (L.normal (turns n))) → finish n ≡ ρ
  unique-finish zero _ = refl
  unique-finish (suc n) (v , ρ) i = v , unique-finish n ρ i

  turn-result : (n : ℕ) (ρ : P.Play (L.normal (turns n))) →
    Path (Σ Circle.S¹ Output) (P.end (L.normal (turns n)) ρ , P.value (L.normal (turns n)) ρ)
                              (Circle.base , lift false)
  turn-result zero _ = refl
  turn-result (suc n) (_ , ρ) = turn-result n ρ

-- All workloads expose the same unannotated receipt space and the same
-- return. The first reply alone identifies a run up to a unique choice
-- of acknowledgments; its visible clock length can still be unbounded.
replies : (f : ℕ → ℕ) → P.Play (L.normal (work f)) ≃ ℕ
replies f = Σ-contractSnd (λ v → finish (f v) , unique-finish (f v))

returned : (f : ℕ → ℕ) (ρ : P.Play (L.normal (work f))) →
  Path (Σ Circle.S¹ Output) (P.end (L.normal (work f)) ρ , P.value (L.normal (work f)) ρ)
                            (Circle.base , lift false)
returned f (v , ρ) = turn-result (f v) ρ

exact-turns : (n : ℕ) (ρ : P.Play (L.normal (turns n))) → travel-count (L.normal (turns n)) ρ ≡ n
exact-turns zero _ = refl
exact-turns (suc n) (_ , ρ) = cong suc (exact-turns n ρ)

exact-length : (n : ℕ) (ρ : P.Play (L.normal (turns n))) → N.count (L.normal (turns n)) ρ ≡ n
exact-length zero _ = refl
exact-length (suc n) (_ , ρ) = cong suc (exact-length n ρ)

-- Close the terminal cut of a travel-only suffix with a path. Reading
-- that certificate composes the exact path carried by each instruction.
Close : ∀ {x} (p : P.Program Output x) → P.Play p → Type₀
Close {x} (P.ret _) _ = x ≡ Circle.base
Close (P.call (R.query _ _) k) _ = ⊥
Close (P.call (R.travel _ _) k) (v , ρ) = Close (k v) ρ

route : ∀ {x} (p : P.Program Output x) (ρ : P.Play p) → Close p ρ → x ≡ Circle.base
route (P.ret _) _ end = end
route (P.call (R.query _ _) k) _ ()
route (P.call (R.travel _ path) k) (v , ρ) end = path ∙ route (k v) ρ end

closed : (n : ℕ) (ρ : P.Play (L.normal (turns n))) → Close (L.normal (turns n)) ρ
closed zero _ = refl
closed (suc n) (_ , ρ) = closed n ρ

physical-turns : (n : ℕ) (ρ : P.Play (L.normal (turns n))) →
  route (L.normal (turns n)) ρ (closed n ρ) ≡ Circle.intLoop (pos n)
physical-turns zero _ = refl
physical-turns (suc n) (_ , ρ) = cong (Circle.loop ∙_) (physical-turns n ρ)
  ∙ Circle.comm-ΩS¹ Circle.loop (Circle.intLoop (pos n))

turns-wind : (n : ℕ) (ρ : P.Play (L.normal (turns n))) →
             Circle.winding (route (L.normal (turns n)) ρ (closed n ρ)) ≡ pos n
turns-wind n ρ = cong Circle.winding (physical-turns n ρ) ∙ Circle.windingℤLoop (pos n)

-- Inclusion alone would suffice for an implementation. Even a merely
-- existing match of each visible count would be enough for this argument.
Includes : (P.Program Output Circle.base → P.Program Output Circle.base → Type₀)
Includes target candidate = (ρ : P.Play target) →
  T.∥ Σ[ τ ∈ P.Play candidate ] travel-count candidate τ ≡ travel-count target ρ ∥₁

Lengths : (P.Program Output Circle.base → P.Program Output Circle.base → Type₀)
Lengths target candidate = (ρ : P.Play target) →
  T.∥ Σ[ τ ∈ P.Play candidate ] N.count candidate τ ≡ N.count target ρ ∥₁

module Workload (latency : ℕ → ℕ) where
  body = L.normal (work latency)

  -- Cofinality itself needs no uniform procedure for picking a high reply.
  Unbounded = (h : ℕ) → T.∥ Σ[ v ∈ ℕ ] h ≤ latency v ∥₁

  private
    module Against (unbounded : Unbounded) (c : K.Code Γ start result) where
      candidate = R.run c initial
      -- Both visible metrics satisfy the same diagonal argument.
      separate : (measure : ∀ {x} (p : P.Program Output x) → P.Play p → ℕ)
        (limited : (τ : P.Play candidate) → measure candidate τ ≤ N.count candidate τ)
        (duration : (v : ℕ) → latency v ≤ measure body (v , finish (latency v))) →
        ((ρ : P.Play body) → T.∥ Σ[ τ ∈ P.Play candidate ] measure candidate τ ≡ measure body ρ ∥₁) → ⊥
      separate measure limited duration replays = T.rec isProp⊥
        (λ { (h , all) → T.rec isProp⊥ (λ { (v , high) → T.rec isProp⊥
          (λ { (τ , matches) → <-asym
            (subst (_< h) matches (≤<-trans (limited τ) (all clock initial τ)))
            (≤-trans high (duration v)) })
          (replays (v , finish (latency v))) }) (unbounded h) }) (Bound.all-receipts c)
        where open import Cubical.Data.Nat.Order using (≤-trans)

  clocks-separate : Unbounded → (c : K.Code Γ start result) → Includes body (R.run c initial) → ⊥
  clocks-separate u c = Against.separate u c travel-count (count≤length (R.run c initial))
    (λ v → subst (latency v ≤_) (sym (exact-turns (latency v) (finish (latency v)))) ≤-refl)

  lengths-separate : Unbounded → (c : K.Code Γ start result) → Lengths body (R.run c initial) → ⊥
  lengths-separate u c = Against.separate u c N.count (λ _ → ≤-refl)
    (λ v → ≤-suc (subst (latency v ≤_) (sym (exact-length (latency v) (finish (latency v)))) ≤-refl))

module Arbitrary = Workload (λ n → n)

not-denotable : (c : K.Code Γ start result) → R.run c initial ≡ L.normal server → ⊥
not-denotable c path = Arbitrary.clocks-separate (λ h → T.∣ h , ≤-refl ∣₁) c
  (subst (Includes (L.normal server)) (sym path) (λ ρ → T.∣ ρ , refl ∣₁))
