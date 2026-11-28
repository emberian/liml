{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxBound where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Unit.Base using (tt*)
import Cubical.HITs.PropositionalTruncation as T
import ConversionSyntaxReflected as C
import EffectFiniteObservation as F
import EffectFiniteUnbounded as N
import ResidentProtocol as RP

-- A continuation only needs its bound at cuts/results reachable by a
-- complete play of its prefix. A blocked operation needs no donor there.
module Sequencing {w c r a b} (sig : RP.Signature w c r)
                  {A : RP.Signature.World sig → Type a} {B : RP.Signature.World sig → Type b}
                  (k : (y : RP.Signature.World sig) → A y → RP.Protocol.Program sig B y) where
  module P = RP.Protocol sig
  module Old = F.For sig A
  module New = F.For sig B

  bounded-bind : (i j : ℕ) {x : P.World} (p : P.Program A x) → Old.Bounds i p →
    ((ρ : P.Play p) → New.Bounds j (k (P.end p ρ) (P.value p ρ))) →
    New.Bounds (i + j) (P.bind p k)
  bounded-bind zero j p () tails
  bounded-bind (suc i) j (P.ret v) _ tails = New.pad (suc i) j (k _ v) (tails tt*)
  bounded-bind (suc i) j (P.call o h) pre tails v =
    bounded-bind i j (h v) (pre v) (λ ρ → tails (v , ρ))

module Source {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) (m : Level) where
  module K = C.Source Atom Edge
  module O = K.O
  module S = O.S
  module Run = K.Run

  module At (G : O.Ground m) {Γ : S.Con} (a : S.Ty (S.names Γ)) (γ : O.Sem.Env G Γ) =
    F.For (Run.signature G) (λ z → O.Sem.El G a (γ , z))

  module Length (G : O.Ground m) {Γ : S.Con} (a : S.Ty (S.names Γ)) (γ : O.Sem.Env G Γ) =
    N.Lengths (Run.signature G) (λ z → O.Sem.El G a (γ , z))

  Uniform : ∀ {Γ x a} → K.Code Γ x a → ℕ → Type _
  Uniform {a = a} c n = (G : O.Ground m) (γ : O.Sem.Env G _) → At.Bounds G a γ n (Run.run G c γ)

  Finite : ∀ {Γ x a} → K.Code Γ x a → Type _
  Finite c = T.∥ Σ ℕ (Uniform c) ∥₁

  private
    fork : ∀ {Γ x a} {t e : K.Code Γ x a} (flag : S.Tm Γ (S.bool Γ)) →
           Finite t → Finite e → Finite (K.inspect flag t e)
    fork {a = a} {t} {e} flag = T.map2 join
      where
      join : Σ ℕ (Uniform t) → Σ ℕ (Uniform e) → Σ ℕ (Uniform (K.inspect flag t e))
      join (i , left) (j , right) = i + j , both
        where
        both : Uniform (K.inspect flag t e) (i + j)
        both G γ with lower (O.Sem.val G flag γ)
        ... | true = subst (λ n → At.Bounds G a γ n (Run.run G t γ))
          (+-comm j i) (At.pad G a γ j i (Run.run G t γ) (left G γ))
        ... | false = At.pad G a γ i j (Run.run G e γ) (right G γ)

    sequence : ∀ {Γ x a} (b : S.Ty (S.names Γ)) (p : K.Code Γ x b)
      (k : K.Code (S.names Γ S.▻ b) (S.at S.last S.drop) (S.pull a (S.lift-name (K.back b)))) →
      Finite p → Finite k → Finite (K.letᶜ b p k)
    sequence {a = a} b p k = T.map2 join
      where
      join : Σ ℕ (Uniform p) → Σ ℕ (Uniform k) → Σ ℕ (Uniform (K.letᶜ b p k))
      join (i , pre) (j , tail) = i + j , λ G γ →
        Sequencing.bounded-bind (Run.signature G)
          {A = λ z → O.Sem.El G b (γ , z)} {B = λ z → O.Sem.El G a (γ , z)}
          (λ z v → Run.run G k ((γ , z) , v)) i j (Run.run G p γ) (pre G γ)
          (λ ρ → tail G ((γ , At.P.end G b γ (Run.run G p γ) ρ) , At.P.value G b γ (Run.run G p γ) ρ))

  -- Each ask and each authored crossing consumes a visible step, including
  -- a reflexive crossing. The bound works before a ground or run is chosen.
  bounded : ∀ {Γ x a} (c : K.Code Γ x a) → Finite c
  bounded (K.returnᶜ _) = T.∣ 1 , (λ _ _ → tt*) ∣₁
  bounded (K.inspect flag t e) = fork {t = t} {e = e} flag (bounded t) (bounded e)
  bounded (K.ask _ _ _ _ k) = T.map (λ { (n , h) → suc n , λ G γ v → h G (γ , v) }) (bounded k)
  bounded (K.cross y route k) = T.map (λ { (n , h) → suc n , λ G γ _ → h G γ }) (bounded k)
  bounded (K.letᶜ b p k) = sequence b p k (bounded p) (bounded k)
  bounded (K.yesᶜ t e i) = isProp→PathP
    (λ j → T.isPropPropTrunc {A = Σ ℕ (Uniform (K.yesᶜ t e j))})
    (fork {t = t} {e = e} (S.bit true) (bounded t) (bounded e)) (bounded t) i
  bounded (K.noᶜ t e i) = isProp→PathP
    (λ j → T.isPropPropTrunc {A = Σ ℕ (Uniform (K.noᶜ t e j))})
    (fork {t = t} {e = e} (S.bit false) (bounded t) (bounded e)) (bounded e) i

  all-receipts : ∀ {Γ x a} (c : K.Code Γ x a) →
    T.∥ Σ[ n ∈ ℕ ] ((G : O.Ground m) (γ : O.Sem.Env G Γ) (ρ : At.P.Play G a γ (Run.run G c γ)) →
                     Length.count G a γ (Run.run G c γ) ρ < n) ∥₁
  all-receipts {a = a} c = T.map (λ { (n , h) →
    n , λ G γ → Length.within G a γ n (Run.run G c γ) (h G γ) }) (bounded c)

  -- At the same uniform horizon, equality of finite observations lifts
  -- uniquely to equality of programs, even against an unbounded candidate.
  full-cut : ∀ {Γ x a} (c : K.Code Γ x a) →
    T.∥ Σ[ n ∈ ℕ ] ((G : O.Ground m) (γ : O.Sem.Env G Γ) (q : At.Body G a γ (O.Sem.val-key G x γ)) →
                     isEquiv (cong {x = Run.run G c γ} {y = q} (At.observe G a γ n))) ∥₁
  full-cut {a = a} c = T.map (λ { (n , h) → n , λ G γ q →
    At.full-at G a γ n (Run.run G c γ) q (h G γ) }) (bounded c)
