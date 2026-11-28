{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentHandler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP

-- One request of an instrument can mean an entire conversation in another.
-- The interpreter retains private, proof-relevant state relating the two
-- cuts. Each answer establishes where its source continuation can run.
module Between {w c r v d u : Level} (S : RP.Signature w c r) (T : RP.Signature v d u) where
  module L = RP.Protocol S
  module R = RP.Protocol T

  record Handler (e : Level) : Type (ℓ-max (ℓ-suc e) (ℓ-max w (ℓ-max c (ℓ-max r (ℓ-max v (ℓ-max d u)))))) where
    field
      State : L.World → R.World → Type e

    Response : (x : L.World) → L.Command x → R.World → Type (ℓ-max r e)
    Response x o z = Σ[ a ∈ L.Answer x o ] State (L.next x o a) z

    field
      interpret : ∀ {x y} → State x y → (o : L.Command x) → R.Program (Response x o) y

  module Using {e : Level} (H : Handler e) where
    open Handler H public

    -- The continuation has both clocks, the relation the handler actually
    -- returned there, and the source value at that particular source cut.
    Tail : ∀ {a b} → (L.World → Type a) → (R.World → Type b) → Type _
    Tail A B = (x : L.World) (y : R.World) → State x y → A x → R.Program B y

    runWith : ∀ {a b x y} {A : L.World → Type a} {B : R.World → Type b}
            → L.Program A x → State x y → Tail A B → R.Program B y
    runWith (L.ret t) h k = k _ _ h t
    runWith (L.call o f) h k =
      R.bind (interpret h o) (λ _ answer → runWith (f (answer .fst)) (answer .snd) k)

    Output : ∀ {a} → (L.World → Type a) → R.World → Type _
    Output A y = Σ[ x ∈ L.World ] Σ[ h ∈ State x y ] A x

    run : ∀ {a x y} {A : L.World → Type a} → L.Program A x → State x y → R.Program (Output A) y
    run p h = runWith p h (λ x _ h a → R.ret (x , h , a))

    source-bind : ∀ {a b f x y} {A : L.World → Type a} {B : L.World → Type b} {F : R.World → Type f}
      (p : L.Program A x) (g : (z : L.World) → A z → L.Program B z) (h : State x y) (k : Tail B F)
      → runWith (L.bind p g) h k ≡ runWith p h (λ x y h a → runWith (g x a) h k)
    source-bind (L.ret t) g h k = refl
    source-bind (L.call o f) g h k i =
      R.bind (interpret h o) (λ _ (v , h′) → source-bind (f v) g h′ k i)

    target-bind : ∀ {a b f x y} {A : L.World → Type a} {B : R.World → Type b} {F : R.World → Type f}
      (p : L.Program A x) (h : State x y) (k : Tail A B) (g : (z : R.World) → B z → R.Program F z)
      → R.bind (runWith p h k) g ≡ runWith p h (λ x y h a → R.bind (k x y h a) g)
    target-bind (L.ret t) h k g = refl
    target-bind (L.call o f) h k g =
      R.bind-assoc (interpret h o) _ g ∙
      (λ i → R.bind (interpret h o) (λ _ (v , h′) → target-bind (f v) h′ k g i))

module Compose {w c r v d u j f n e e′ : Level}
  (S : RP.Signature w c r) (T : RP.Signature v d u) (V : RP.Signature j f n)
  (H : Between.Handler S T e) (K : Between.Handler T V e′) where
  private
    module ST = Between.Using S T H
    module TV = Between.Using T V K
    module SV = Between S V
    module L = RP.Protocol S
    module M = RP.Protocol T
    module R = RP.Protocol V

  composed : SV.Handler (ℓ-max v (ℓ-max e e′))
  SV.Handler.State composed x z = Σ[ y ∈ M.World ] Σ[ h ∈ ST.State x y ] TV.State y z
  SV.Handler.interpret composed (y , h , t) o =
    TV.runWith (ST.interpret h o) t
      (λ y′ z′ t′ (a , h′) → R.ret (a , y′ , h′ , t′))

  module Both = SV.Using composed

  -- A middle vat may have made many calls and changed its private state
  -- before answering a single outer question. Compiling the handlers into
  -- one gives the same target program for every dependent continuation.
  fusion : ∀ {a b f x y z} {A : L.World → Type a} {B : M.World → Type b} {F : R.World → Type f}
    (p : L.Program A x) (h : ST.State x y) (t : TV.State y z)
    (k : ST.Tail A B) (g : TV.Tail B F)
    → Both.runWith p (y , h , t) (λ x z (y , h , t) a → TV.runWith (k x y h a) t g)
      ≡ TV.runWith (ST.runWith p h k) t g
  fusion (L.ret a) h t k g = refl
  fusion (L.call o f) h t k g =
    TV.target-bind (ST.interpret h o) t _ _
    ∙ (λ i → TV.runWith (ST.interpret h o) t
        (λ y z t′ (v , h′) → fusion (f v) h′ t′ k g i))
    ∙ sym (TV.source-bind (ST.interpret h o) _ t g)
