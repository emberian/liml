{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicReadback where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import DependentInterfaceSyntax
import DependentInterfaceGeneratedConversion
import PureLambdaDenotation
import PureLambdaSoundness as SN
import PureLambdaStructure as St
import PureLambdaMixedCoherence

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module S = DependentInterfaceSyntax.Language K T Answers
  open S using (module I)
  module G = DependentInterfaceGeneratedConversion.Model K T
  module D = I.D

  private variable
    Γ : L.Ctx
    a b : L.Ty
    Ω : I.Context Γ

  module At {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) where
    module O = G.N.At Ω A
    module C = G.At Ω A

    -- A representative is built in the original Expr grammar. Its conversion
    -- records how both the body and its world-indexed evidence got there.
    record Realizes (x : O.Raw) : Type (ℓ-suc ℓ) where
      constructor realize
      field
        normal : O.Normal
        expression : S.Expr Ω A (O.emit normal)
        conversion : O.Compatible x (O.emit normal)
    open Realizes public

    readback : ∀ {x} → Realizes x → S.Expr Ω A (O.emit (O.normalize x))
    readback (realize n d p) = subst (λ m → S.Expr Ω A (O.emit m))
      (sym (C.preserves p ∙ C.stable n)) d

    ready : ∀ {n} → S.Expr Ω A (O.emit n) → Realizes (O.emit n)
    ready {n} d = realize n d (L.eq-refl , refl)

    preconvert : ∀ {x y} → O.Compatible x y → Realizes y → Realizes x
    preconvert (e , p) (realize n d (f , q)) = realize n d
      (L.eq-trans e f , λ i γ → compPathP' {B = A γ} (λ j → p j γ) (λ j → q j γ) i)

    recognize : ∀ {x} → S.Expr Ω A x → (n : L.Nf Γ a) → fst x ≡ L.embed n → Realizes x
    recognize {x = t , h} d n p = subst Realizes (sym typed-path)
      (ready {n = n , subst O.Proof p h} (subst (S.Expr Ω A) typed-path d))
      where
      typed-path : (t , h) ≡ (L.embed n , subst O.Proof p h)
      typed-path i = p i , subst-filler O.Proof p h i

  module Weak {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a) (B : I.Family Ω b) where
    module Source = At Ω A
    module Target = At (I.extend Ω B) (I.weaken {Ω = Ω} {A = B} A)
    private module M = PureLambdaMixedCoherence.Model K T

    -- The square for the actual rename-eval path is essential when A carries
    -- homotopy. Weakening transports both endpoints along its two side paths.
    compatible : ∀ {x y} → Source.O.Compatible x y →
      Target.O.Compatible (I.weaken-term {Ω = Ω} {A = B} A x)
        (I.weaken-term {Ω = Ω} {A = B} A y)
    compatible (e , p) = St.rename-eq L.wk e , λ i → λ { (γ , z , hz) →
      subst (A γ) (λ j → M.rename-square L.wk e (D.extend (I.env Ω γ) z) (~ j) i) (p i γ) }

    weaken : ∀ {x} → S.Form Ω B → Source.Realizes x →
      Target.Realizes (I.weaken-term {Ω = Ω} {A = B} A x)
    weaken F (Source.realize (n , h) d p) = Target.preconvert (compatible p)
      (Target.recognize (S.wk {Ω = Ω} {A = A} {B = B} F d) (L.renNf L.wk n) (SN.rename-embed L.wk n))


  module Dep {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a) (B : I.Family (I.extend Ω A) b) where
    module Arg = At Ω A
    module Body = At (I.extend Ω A) B
    module Fun = At Ω (I.Pi {Ω = Ω} A B)
    module Pair = At Ω (I.Sum {Ω = Ω} A B)
    module Res (x : Arg.O.Raw) = At Ω (I.at {Ω = Ω} {A = A} B x)

    bind : ∀ {y} → S.Form Ω A → Body.Realizes y → Fun.Realizes (I.bind {Ω = Ω} {A = A} {B = B} y)
    bind F (Body.realize (n , h) d (e , p)) =
      Fun.realize (L.abs n , λ γ x hx → h (γ , x , hx)) (S.lam F d)
        (L.eq-lam e , λ i γ x hx → p i (γ , x , hx))

    -- Both fields can reduce. Normalize the second in its initial fiber,
    -- then carry its whole intrinsic derivation through the observed change
    -- to the first field and its warrant. Its written normal body stays fixed.
    pack : ∀ {x y} → S.Form (I.extend Ω A) B → Arg.Realizes x → Res.Realizes x y →
      Pair.Realizes (I.pack {Ω = Ω} {A = A} {B = B} x y)
    pack {x} {y} F (Arg.realize (u , h) du (e , p)) (Res.realize (v , k) dv (f , q)) =
      Pair.preconvert (L.eq-pair L.eq-refl f , λ i γ → snd x γ , q i γ)
        (Pair.realize (L.pairN u v , λ γ → h γ , w i1 γ)
          (S.pair {Ω = Ω} {A = A} {B = B} F du dv′)
          (L.eq-pair e L.eq-refl , λ i γ → p i γ , w i γ))
      where
      target : (i : _) → I.Family Ω b
      target i γ z = B (γ , D.sound e (I.env Ω γ) i , p i γ) z
      w : PathP (λ i → I.Evidence {Ω = Ω} (target i) (L.embed v)) k
        (transport (λ i → I.Evidence {Ω = Ω} (target i) (L.embed v)) k)
      w = transport-filler (λ i → I.Evidence {Ω = Ω} (target i) (L.embed v)) k
      dv′ = transport (λ i → S.Expr Ω (target i) (L.embed v , w i)) dv

    first-pack : ∀ {x y} → Arg.Realizes x →
      Arg.Realizes (I.first {Ω = Ω} {A = A} {B = B} (I.pack {Ω = Ω} {A = A} {B = B} x y))
    first-pack {x} {y} = Arg.preconvert (L.eq-beta-first (fst x) (fst y) , refl)

    second-pack : ∀ {x y} → Res.Realizes x y →
      Res.Realizes x (I.second {Ω = Ω} {A = A} {B = B} (I.pack {Ω = Ω} {A = A} {B = B} x y))
    second-pack {x} {y} = Res.preconvert x (L.eq-beta-second (fst x) (fst y) , refl)

