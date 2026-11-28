{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceBetaEta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (Iso; iso; compIso; invIso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-iso-fst)
import PureLambdaSyntax as L
import PureLambdaEliminators as E
import PureLambdaEquations using (nf-invariant)
import DependentInterface
import DependentInterfaceNormalization

module Model {ℓ} (Key Ticket : Type ℓ) where
  module I = DependentInterface.Model Key Ticket
  module N = DependentInterfaceNormalization.Model Key Ticket

  module At {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a)
            (B : I.Family (I.extend Ω A) b) where
    module Arg = N.At Ω A
    module Body = N.At (I.extend Ω A) B
    module Fun = N.At Ω (I.Pi {Ω = Ω} A B)
    module Pair = N.At Ω (I.Sum {Ω = Ω} A B)
    module Result (x : Arg.Normal) = N.At Ω (I.at {Ω = Ω} {A = A} B (Arg.emit x))

    private
      arrow-code : Iso (L.Nf (Γ L.▻ a) b) (L.Nf Γ (a L.⇒ b))
      arrow-code = iso L.abs L.unrollNf L.roll-unroll (λ _ → refl)

      pair-code : Iso (L.Nf Γ a × L.Nf Γ b) (L.Nf Γ (a L.⊗ b))
      pair-code = iso L.rollNf L.unrollNf L.roll-unroll (λ _ → refl)

      -- The world of the body contains the supplied argument AND its
      -- witness. Currying this world gives exactly the evidence of Pi.
      Curry : Type ℓ
      Curry = Σ[ u ∈ L.Nf (Γ L.▻ a) b ] Fun.Proof (L.lam (L.embed u))

      curry : Iso Body.Normal Curry
      curry = iso (λ { (u , h) → u , λ γ x hx → h (γ , x , hx) })
                  (λ { (u , h) → u , λ γ → h (fst γ) (fst (snd γ)) (snd (snd γ)) })
                  (λ _ → refl) (λ _ → refl)

    pi-iso : Iso Body.Normal Fun.Normal
    pi-iso = compIso curry (Σ-cong-iso-fst {B = λ n → Fun.Proof (L.embed n)} arrow-code)

    pi-normal : Fun.Normal ≃ Body.Normal
    pi-normal = isoToEquiv (invIso pi-iso)

    bindN : Body.Normal → Fun.Normal
    bindN = Iso.fun pi-iso

    unbindN : Fun.Normal → Body.Normal
    unbindN = Iso.inv pi-iso

    pi-beta : (y : Body.Normal) → unbindN (bindN y) ≡ y
    pi-beta = Iso.leftInv pi-iso

    pi-eta : (f : Fun.Normal) → bindN (unbindN f) ≡ f
    pi-eta = Iso.rightInv pi-iso

    emit-bind : (y : Body.Normal) →
      Fun.emit (bindN y) ≡ I.bind {Ω = Ω} {A = A} {B = B} (Body.emit y)
    emit-bind y = refl

    Parts : Type ℓ
    Parts = Σ[ x ∈ Arg.Normal ] Result.Normal x

    private
      Together : Type ℓ
      Together = Σ[ p ∈ (L.Nf Γ a × L.Nf Γ b) ]
        Pair.Proof (L.pairT (L.embed (fst p)) (L.embed (snd p)))

      -- Split the witness at every world. The second field is typed
      -- over the first value and the very first witness returned there.
      gather : Iso Parts Together
      gather = iso
        (λ { ((u , h) , v , k) → (u , v) , λ γ → h γ , k γ })
        (λ { ((u , v) , w) → (u , λ γ → fst (w γ)) , (v , λ γ → snd (w γ)) })
        (λ _ → refl) (λ _ → refl)

    sum-iso : Iso Parts Pair.Normal
    sum-iso = compIso gather (Σ-cong-iso-fst {B = λ n → Pair.Proof (L.embed n)} pair-code)

    sum-normal : Pair.Normal ≃ Parts
    sum-normal = isoToEquiv (invIso sum-iso)

    packN : Parts → Pair.Normal
    packN = Iso.fun sum-iso

    unpackN : Pair.Normal → Parts
    unpackN = Iso.inv sum-iso

    sum-beta : (s : Parts) → unpackN (packN s) ≡ s
    sum-beta = Iso.leftInv sum-iso

    sum-eta : (p : Pair.Normal) → packN (unpackN p) ≡ p
    sum-eta = Iso.rightInv sum-iso

    emit-pack : (s : Parts) →
      Pair.emit (packN s) ≡ I.pack {Ω = Ω} {A = A} {B = B} (Arg.emit (fst s)) (Result.emit (fst s) (snd s))
    emit-pack s = refl

    observe-parts : Parts → (γ : I.World Ω) →
      Σ (I.D.Val a × I.D.Val b) (I.Sum {Ω = Ω} A B γ)
    observe-parts (x , y) γ =
      let u = Arg.observe (Arg.emit x) γ
          v = Result.observe x (Result.emit x y) γ
      in (fst u , fst v) , snd u , snd v

    unpack-observes : (p : Pair.Normal) (γ : I.World Ω) →
      observe-parts (unpackN p) γ ≡ Pair.observe (Pair.emit p) γ
    unpack-observes p γ = cong (λ q → Pair.observe (Pair.emit q) γ) (sum-eta p)

    -- Both projection conversions include the path of actual evidence.
    -- The dependent target of second mentions the exact first witness.
    first-converts : (s : Parts) → Arg.Compatible
      (I.first {Ω = Ω} {A = A} {B = B} (Pair.emit (packN s))) (Arg.emit (fst s))
    first-converts ((u , h) , v , k) =
      L.eq-beta-first (L.embed u) (L.embed v) , λ i γ → h γ

    second-converts : (s : Parts) → Result.Compatible (fst s)
      (I.second {Ω = Ω} {A = A} {B = B} (Pair.emit (packN s))) (Result.emit (fst s) (snd s))
    second-converts ((u , h) , v , k) =
      L.eq-beta-second (L.embed u) (L.embed v) , λ i γ → k γ

    call-body : (y : Body.Normal) (x : Arg.Normal) (γ : I.World Ω) →
      Result.observe x (I.call {Ω = Ω} {A = A} {B = B} (Fun.emit (bindN y)) (Arg.emit x)) γ ≡
      Body.observe (Body.emit y) (γ , Arg.observe (Arg.emit x) γ)
    call-body y x γ = refl

    -- Applying a normal function uses its open body. The section carries
    -- the complete argument witness into the extended world.
    module Apply (x : Arg.Normal) where
      private
        plug = I.section {Ω = Ω} {A = A} (Arg.emit x)
        module Sub = N.Substitution plug B

      applyN : Fun.Normal → Result.Normal x
      applyN f = Sub.normal-substitute (unbindN f)

      apply-code : (f : Fun.Normal) → fst (applyN f) ≡ E.appNf (fst f) (fst x)
      apply-code f = sym (PureLambdaEquations.nf-invariant
        (L.eq-beta (L.embed (fst (unbindN f))) (L.embed (fst x)))) ∙
        cong (λ g → E.appNf (fst g) (fst x)) (pi-eta f)

      apply-observes : (f : Fun.Normal) (γ : I.World Ω) →
        Result.observe x (Result.emit x (applyN f)) γ ≡
        Result.observe x (I.call {Ω = Ω} {A = A} {B = B} (Fun.emit f) (Arg.emit x)) γ
      apply-observes f γ =
        sym (λ i → Result.observes x (I.substitute {A = B} plug (Body.emit body)) i γ) ∙
        sym (λ i → Sub.observe-substitute (Body.emit body) i γ) ∙
        sym (call-body body x γ) ∙
        cong (λ g → Result.observe x (I.call {Ω = Ω} {A = A} {B = B}
          (Fun.emit g) (Arg.emit x)) γ) (pi-eta f)
        where
        body = unbindN f
