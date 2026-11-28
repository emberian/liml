{-# OPTIONS --cubical --safe --guardedness #-}
module DependentIntrinsicNeutral where

open import Cubical.Foundations.Prelude
import PureLambdaNormal as L
import PureLambdaSoundness as SN
import PureLambdaStructure as St
import DependentIntrinsicReadback

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module R = DependentIntrinsicReadback.Model K T Answers
  module S = R.S
  module I = S.I
  module D = I.D

  module At {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) where
    module O = R.G.N.At Ω A

    record Neutral (x : O.Raw) : Type (ℓ-suc ℓ) where
      constructor spine
      field
        head : L.Ne Γ a
        witness : O.Proof (L.embedNe head)
        expression : S.Expr Ω A (L.embedNe head , witness)
        conversion : O.Compatible x (L.embedNe head , witness)

  atom-key : ∀ {Γ} (Ω : I.Context Γ) (A : I.Family Ω L.key) {x} →
    At.Neutral Ω A x → R.At.Realizes Ω A x
  atom-key Ω A (At.spine n h d p) = R.At.realize (L.atomK n , h) d p

  atom-ticket : ∀ {Γ} (Ω : I.Context Γ) (A : I.Family Ω L.ticket) {x} →
    At.Neutral Ω A x → R.At.Realizes Ω A x
  atom-ticket Ω A (At.spine n h d p) = R.At.realize (L.atomT n , h) d p

  variable-head : ∀ {Γ a} (Ω : I.Context Γ) (A : I.Family Ω a) → S.Form Ω A →
    At.Neutral (I.extend Ω A) (I.weaken {Ω = Ω} {A = A} A) (I.newest {Ω = Ω} A)
  variable-head Ω A F = At.spine (L.head L.vz) _ (S.top F) (L.eq-refl , refl)

  weaken : ∀ {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a) (B : I.Family Ω b) {x} →
    S.Form Ω B → At.Neutral Ω A x → At.Neutral (I.extend Ω B) (I.weaken {Ω = Ω} {A = B} A)
      (I.weaken-term {Ω = Ω} {A = B} A x)
  weaken Ω A B {x} F (At.spine n h d p) =
    At.spine (L.renNe L.wk n) _ (fst moved) (snd moved)
    where
    module W = R.Weak Ω A B
    target = I.weaken {Ω = Ω} {A = B} A
    wk = I.weaken-term {Ω = Ω} {A = B} A
    t = wk (L.embedNe n , h)
    e = SN.rename-embedNe L.wk n
    typed-path : t ≡ (L.embedNe (L.renNe L.wk n) , subst W.Target.O.Proof e (snd t))
    typed-path i = e i , subst-filler W.Target.O.Proof e (snd t) i
    result : W.Target.O.Raw → Type _
    result z = Σ[ d′ ∈ S.Expr (I.extend Ω B) target z ] W.Target.O.Compatible (wk x) z
    moved : result (typed-path i1)
    moved = subst result typed-path (S.wk {Ω = Ω} {A = A} {B = B} F d , W.compatible {x = x} p)

  -- A neutral elimination may change its result family as its operands
  -- reduce. Bring the endpoint derivation back to the source family at fixed
  -- written code while the conversion transports along both changes.
  backward : ∀ {Γ a} {Ω : I.Context Γ} {A B : I.Family Ω a} (F : A ≡ B) {t h}
    (n : L.Ne Γ a) {k} (e : t L.≈ L.embedNe n)
    (p : PathP (λ i → (γ : I.World Ω) → F i γ (D.sound e (I.env Ω γ) i)) h k) →
    S.Expr Ω B (L.embedNe n , k) → At.Neutral Ω A (t , h)
  backward {Ω = Ω} F n {k} e p d = At.spine n (w i1) d′ (e , λ i →
    transp (λ j → (γ : I.World Ω) → F (i ∧ ~ j) γ (D.sound e (I.env Ω γ) i)) (~ i) (p i))
    where
    w = transport-filler (λ i → I.Evidence {Ω = Ω} (F (~ i)) (L.embedNe n)) k
    d′ = transport (λ i → S.Expr Ω (F (~ i)) (L.embedNe n , w i)) d

  module Dep {Γ a b} (Ω : I.Context Γ) (A : I.Family Ω a) (B : I.Family (I.extend Ω A) b) where
    module C = R.Dep Ω A B
    module Arg = At Ω A
    module Fun = At Ω (I.Pi {Ω = Ω} A B)
    module Pair = At Ω (I.Sum {Ω = Ω} A B)
    module Res (x : C.Arg.O.Raw) = At Ω (I.at {Ω = Ω} {A = A} B x)

    app : ∀ {f x} → S.Form (I.extend Ω A) B → Fun.Neutral f → C.Arg.Realizes x →
      Res.Neutral x (I.call {Ω = Ω} {A = A} {B = B} f x)
    app F (Fun.spine n h dn (e , p)) (C.Arg.realize (u , k) du (d , q)) =
      backward {Ω = Ω} (λ i γ z → B (γ , D.sound d (I.env Ω γ) i , q i γ) z)
        (n L.· u) (L.eq-app e d) (λ i γ → p i γ (D.sound d (I.env Ω γ) i) (q i γ))
        (S.app {Ω = Ω} {A = A} {B = B} F dn du)

    first : ∀ {z} → S.Form Ω A → Pair.Neutral z →
      Arg.Neutral (I.first {Ω = Ω} {A = A} {B = B} z)
    first F (Pair.spine n h d (e , p)) = Arg.spine (L.firstN n) _
      (S.first {Ω = Ω} {A = A} {B = B} F d) (L.eq-first e , λ i γ → fst (p i γ))

    second : ∀ {z} → S.Form Ω A → S.Form (I.extend Ω A) B → Pair.Neutral z →
      Res.Neutral (I.first {Ω = Ω} {A = A} {B = B} z)
        (I.second {Ω = Ω} {A = A} {B = B} z)
    second F H (Pair.spine n h d (e , p)) =
      backward {Ω = Ω} (λ i γ v → B (γ , fst (D.sound e (I.env Ω γ) i) , fst (p i γ)) v)
        (L.secondN n) (L.eq-second e) (λ i γ → snd (p i γ))
        (S.second {Ω = Ω} {A = A} {B = B} F H d)

