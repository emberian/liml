{-# OPTIONS --cubical --safe --guardedness #-}
module ProductiveRefoliation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Unit.Base using (tt*)
import PersistentImage
import ResidentProtocol as RP

-- Install a private countdown before each observation. The number of
-- local idle ticks may depend on the newly reached state and need have
-- no uniform bound. Idle ticks are actual null receipts in the new graph.
module Stalls {s r : Level} (S : Type s) (R : S → Type r) (N : (x : S) → R x → S)
              (delay : S → ℕ) where
  module G = PersistentImage.Graph S R N
  open G.Session

  Position = Σ S (λ _ → ℕ)
  Signal : Position → Type r
  Signal (x , zero) = R x
  Signal (x , suc n) = Cubical.Data.Unit.Base.Unit*

  tick : (z : Position) → Signal z → Position
  tick (x , zero) a = N x a , delay (N x a)
  tick (x , suc n) _ = x , n
  module T = PersistentImage.Graph Position Signal tick

  wake : ∀ {x} (n : ℕ) → T.Session (x , n) → T.Session (x , zero)
  wake zero t = t
  wake (suc n) t = wake n (T.Session.later t)

  squeeze : ∀ {x} → T.Session (x , zero) → G.Session x
  receipt (squeeze t) = T.Session.receipt t
  later (squeeze {x} t) = squeeze (wake (delay (N x (T.Session.receipt t))) (T.Session.later t))

  emit : ∀ {x} (n : ℕ) → G.Session x → T.Session (x , n)
  T.Session.receipt (emit zero s) = receipt s
  T.Session.later (emit {x} zero s) = emit (delay (N x (receipt s))) (later s)
  T.Session.receipt (emit (suc n) s) = tt*
  T.Session.later (emit (suc n) s) = emit n s

  private
    awake : ∀ {x} (n : ℕ) (s : G.Session x) → wake n (emit n s) ≡ emit zero s
    awake zero s = refl
    awake (suc n) s = awake n s

    elapsed : ∀ {x} (n : ℕ) (t : T.Session (x , n)) → emit n (squeeze (wake n t)) ≡ t
    T.Session.receipt (elapsed zero t i) = T.Session.receipt t
    T.Session.later (elapsed {x} zero t i) = elapsed (delay (N x (T.Session.receipt t))) (T.Session.later t) i
    T.Session.receipt (elapsed (suc n) t i) = tt*
    T.Session.later (elapsed (suc n) t i) = elapsed n (T.Session.later t) i

    recover : ∀ {x y} (p : x ≡ y) (t : T.Session (x , zero)) (s : G.Session y)
      (h : PathP (λ i → T.Session (p i , zero)) t (emit zero s)) →
      PathP (λ i → G.Session (p i)) (squeeze t) s
    receipt (recover p t s h i) = T.Session.receipt (h i)
    later (recover p t s h i) =
      recover next (wake (delay (next i0)) (T.Session.later t)) (later s)
        ((λ j → wake (delay (next j)) (T.Session.later (h j))) ▷ awake (delay (next i1)) (later s)) i
      where next = λ j → N (p j) (T.Session.receipt (h j))

  clock-equivalence : (x : S) (n : ℕ) → G.Session x ≃ T.Session (x , n)
  clock-equivalence x n = isoToEquiv (iso (emit n) (λ t → squeeze (wake n t)) (elapsed n)
                          (λ s → recover refl (wake n (emit n s)) s (awake n s)))

  cone-equivalence : (x : S) (n : ℕ) → G.Cone x ≃ T.Cone (x , n)
  cone-equivalence x n = invEquiv (isoToEquiv (G.session-limit x)) ∙ₑ clock-equivalence x n
                         ∙ₑ isoToEquiv (T.session-limit (x , n))

-- A change of foliation is itself an interactive program. Every turn
-- acquires one receipt, then runs an arbitrary query program to decide
-- whether to stop or to acquire more. Its return becomes the next clock
-- state. The retained block is a complete play of this particular program.
module ProgramClock {s r c : Level} (S : Type s) (R : S → Type r)
                    (N : (x : S) → R x → S) (Clock : S → Type c) where
  module G = PersistentImage.Graph S R N
  open G.Session

  source : RP.Signature s ℓ-zero r
  RP.Signature.World source = S
  RP.Signature.Command source _ = Cubical.Data.Unit.Base.Unit
  RP.Signature.Answer source x _ = R x
  RP.Signature.next source x _ = N x
  module P = RP.Protocol source

  observe : ∀ {x} (p : P.Program Clock x) → G.Session x → P.Play p
  observe (P.ret c) t = tt*
  observe (P.call _ k) t = receipt t , observe (k (receipt t)) (later t)

  suffix : ∀ {x} (p : P.Program Clock x) (t : G.Session x) →
           G.Session (P.end p (observe p t))
  suffix (P.ret c) t = t
  suffix (P.call _ k) t = suffix (k (receipt t)) (later t)

  module By (decide : (x : S) → Clock x → (a : R x) → P.Program Clock (N x a)) where
    Position = Σ S Clock
    turn : (z : Position) → P.Program Clock (fst z)
    turn (x , c) = P.call Cubical.Data.Unit.Base.tt (decide x c)
    Block : Position → Type r
    Block z = P.Play (turn z)
    move : (z : Position) → Block z → Position
    move z ρ = P.end (turn z) ρ , P.value (turn z) ρ
    module B = PersistentImage.Graph Position Block move

    group : {x : S} (c : Clock x) → G.Session x → B.Session (x , c)
    B.Session.receipt (group {x} c t) = observe (turn (x , c)) t
    B.Session.later (group {x} c t) =
      group (P.value (turn (x , c)) (observe (turn (x , c)) t)) (suffix (turn (x , c)) t)

    -- With a partially replayed block, the next source receipt either
    -- lies in its remaining play or is the first receipt of the next turn.
    feed : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p) →
           B.Session (P.end p ρ , P.value p ρ) → G.Session x
    receipt (feed (P.ret c) _ t) = fst (B.Session.receipt t)
    later (feed {x} (P.ret c) _ t) =
      feed (decide x c (fst (B.Session.receipt t))) (snd (B.Session.receipt t)) (B.Session.later t)
    receipt (feed (P.call _ k) (a , ρ) t) = a
    later (feed (P.call _ k) (a , ρ) t) = feed (k a) ρ t

    flatten : {z : Position} → B.Session z → G.Session (fst z)
    flatten {x , c} t = feed (P.ret c) tt* t

    private
      feed-group : ∀ {x} (p : P.Program Clock x) (t : G.Session x) →
        feed p (observe p t) (group (P.value p (observe p t)) (suffix p t)) ≡ t
      receipt (feed-group (P.ret c) t i) = receipt t
      later (feed-group {x} (P.ret c) t i) = feed-group (decide x c (receipt t)) (later t) i
      receipt (feed-group (P.call _ k) t i) = receipt t
      later (feed-group (P.call _ k) t i) = feed-group (k (receipt t)) (later t) i

      View : ∀ {x} → P.Program Clock x → Type r
      View p = Σ[ ρ ∈ P.Play p ] G.Session (P.end p ρ)
      split : ∀ {x} (p : P.Program Clock x) → G.Session x → View p
      split p t = observe p t , suffix p t

      prefix : ∀ {x} (k : (a : R x) → P.Program Clock (N x a)) (a : R x) →
               View (k a) → View (P.call Cubical.Data.Unit.Base.tt k)
      prefix k a (ρ , t) = (a , ρ) , t

      consumed : ∀ {x} (p : P.Program Clock x) (ρ : P.Play p)
        (t : B.Session (P.end p ρ , P.value p ρ)) → split p (feed p ρ t) ≡ (ρ , flatten t)
      consumed (P.ret c) _ t = refl
      consumed (P.call _ k) (a , ρ) t = cong (prefix k a) (consumed (k a) ρ t)

      cut : {z : Position} (t : B.Session z) → split (turn z) (flatten t) ≡
            (B.Session.receipt t , flatten (B.Session.later t))
      cut {x , c} t = cong (prefix (decide x c) (fst (B.Session.receipt t)))
        (consumed (decide x c (fst (B.Session.receipt t))) (snd (B.Session.receipt t)) (B.Session.later t))

      exposed : {z z′ : Position} (p : z ≡ z′)
        {t : G.Session (fst z)} (u : B.Session z′)
        (e : PathP (λ i → G.Session (fst (p i))) t (flatten u)) →
        PathP (λ i → View (turn (p i)))
          (split (turn z) t) (B.Session.receipt u , flatten (B.Session.later u))
      exposed p u e = (λ i → split (turn (p i)) (e i)) ▷ cut u

      grouped : {z z′ : Position} (p : z ≡ z′) (t : G.Session (fst z)) (u : B.Session z′)
        (e : PathP (λ i → G.Session (fst (p i))) t (flatten u)) →
        PathP (λ i → B.Session (p i)) (group (snd z) t) u
      B.Session.receipt (grouped p t u e i) = exposed p u e i .fst
      B.Session.later (grouped p t u e i) =
        grouped (λ j → move (p j) (exposed p u e j .fst))
          (suffix (turn (p i0)) t) (B.Session.later u) (λ j → exposed p u e j .snd) i

    session-equivalence : (z : Position) → G.Session (fst z) ≃ B.Session z
    session-equivalence (x , c) = isoToEquiv (iso (group c) flatten
      (λ t → grouped refl (flatten t) t refl) (λ t → feed-group (P.ret c) t))

    module Timed (delay : Position → ℕ) where
      module T = Stalls Position Block move delay

      history : (z : Position) (n : ℕ) → G.Session (fst z) ≃ T.T.Session (z , n)
      history z n = session-equivalence z ∙ₑ T.clock-equivalence z n

      observations : (z : Position) (n : ℕ) → G.Cone (fst z) ≃ T.T.Cone (z , n)
      observations z n = invEquiv (isoToEquiv (G.session-limit (fst z))) ∙ₑ history z n
                         ∙ₑ isoToEquiv (T.T.session-limit (z , n))
