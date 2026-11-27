{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentProtocol where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Unit.Base using (Unit*; tt*)

-- An answer has the type of *this command at this world*. It determines
-- where its continuation is allowed to run. All these types can have paths.
record Signature (w c r : Level) : Type (ℓ-suc (ℓ-max w (ℓ-max c r))) where
  field
    World   : Type w
    Command : World → Type c
    Answer  : (x : World) → Command x → Type r
    next    : (x : World) (o : Command x) → Answer x o → World

module Protocol {w c r : Level} (S : Signature w c r) where
  open Signature S public

  data Program {a : Level} (A : World → Type a) (x : World)
       : Type (ℓ-max w (ℓ-max c (ℓ-max r a))) where
    ret  : A x → Program A x
    call : (o : Command x) → ((v : Answer x o) → Program A (next x o v)) → Program A x

  -- A receipt is a dependent sequence of the replies to the requests
  -- actually made. Merely reaching a world forgets these choices.
  Play : ∀ {a A x} → Program {a} A x → Type r
  Play (ret y) = Unit*
  Play {x = x} (call o k) = Σ[ v ∈ Answer x o ] Play (k v)

  end : ∀ {a A x} (p : Program {a} A x) → Play p → World
  end {x = x} (ret y) _ = x
  end (call o k) (v , tail) = end (k v) tail

  value : ∀ {a A x} (p : Program {a} A x) (ρ : Play p) → A (end p ρ)
  value (ret y) _ = y
  value (call o k) (v , tail) = value (k v) tail

  Diamond : ∀ {a b A x} (p : Program {a} A x) → (Play p → Type b) → Type (ℓ-max r b)
  Diamond p B = Σ[ ρ ∈ Play p ] B ρ

  Box : ∀ {a b A x} (p : Program {a} A x) → (Play p → Type b) → Type (ℓ-max r b)
  Box p B = (ρ : Play p) → B ρ

  bind : ∀ {a b A B x} → Program {a} A x → ((y : World) → A y → Program {b} B y) → Program B x
  bind {x = x} (ret z) k = k x z
  bind (call o f) k = call o (λ v → bind (f v) k)

  bind-unit : ∀ {a A x} (p : Program {a} A x) → bind p (λ _ → ret) ≡ p
  bind-unit (ret z) = refl
  bind-unit (call o f) i = call o (λ v → bind-unit (f v) i)

  bind-assoc : ∀ {a b d A B D x} (p : Program {a} A x)
    (k : (y : World) → A y → Program {b} B y)
    (h : (y : World) → B y → Program {d} D y)
    → bind (bind p k) h ≡ bind p (λ y z → bind (k y z) h)
  bind-assoc (ret z) k h = refl
  bind-assoc (call o f) k h i = call o (λ v → bind-assoc (f v) k h i)

  module Sequencing {a b : Level} {A : World → Type a} {B : World → Type b}
                    (k : (y : World) → A y → Program B y) where
    TwoPlays : ∀ {x} (p : Program A x) → Type r
    TwoPlays p = Σ[ ρ ∈ Play p ] Play (k (end p ρ) (value p ρ))

    split-play : ∀ {x} (p : Program A x) → Play (bind p k) → TwoPlays p
    split-play (ret z) τ = tt* , τ
    split-play (call o f) (v , τ) with split-play (f v) τ
    ... | ρ , σ = (v , ρ) , σ

    glue-play : ∀ {x} (p : Program A x) → TwoPlays p → Play (bind p k)
    glue-play (ret z) (_ , τ) = τ
    glue-play (call o f) ((v , ρ) , σ) = v , glue-play (f v) (ρ , σ)

    glue-split : ∀ {x} (p : Program A x) (τ : Play (bind p k)) → glue-play p (split-play p τ) ≡ τ
    glue-split (ret z) τ = refl
    glue-split (call o f) (v , τ) i = v , glue-split (f v) τ i

    split-glue : ∀ {x} (p : Program A x) (τ : TwoPlays p) → split-play p (glue-play p τ) ≡ τ
    split-glue (ret z) (tt* , τ) = refl
    split-glue (call o f) ((v , ρ) , σ) i = (v , h i .fst) , h i .snd
      where h = split-glue (f v) (ρ , σ)

    sequence-equiv : ∀ {x} (p : Program A x) → Play (bind p k) ≃ TwoPlays p
    sequence-equiv p = isoToEquiv (iso (split-play p) (glue-play p) (split-glue p) (glue-split p))

  open Sequencing public

  -- An interpreter supplies its behaviour on a return and a request.
  -- The laws below determine its map on every open interaction tree.
  module Interpretation {a b} {A : World → Type a} (M : World → Type b)
     (pure : ∀ {x} → A x → M x)
     (handle : ∀ {x} (o : Command x) → ((v : Answer x o) → M (next x o v)) → M x) where
    fold : ∀ {x} → Program A x → M x
    fold (ret z) = pure z
    fold (call o f) = handle o (λ v → fold (f v))

    fold-unique : (g : ∀ {x} → Program A x → M x)
      → (∀ {x} (z : A x) → g (ret z) ≡ pure z)
      → (∀ {x} (o : Command x) (f : (v : Answer x o) → Program A (next x o v))
         → g (call o f) ≡ handle o (λ v → g (f v)))
      → ∀ {x} (p : Program A x) → g p ≡ fold p
    fold-unique g gr gc (ret z) = gr z
    fold-unique g gr gc (call o f) =
      gc o f ∙ cong (handle o) (funExt (λ v → fold-unique g gr gc (f v)))
  open Interpretation public

  move : ∀ {a} {A : World → Type a} {x y} → x ≡ y → Program A x → Program A y
  move {A = A} p = subst (Program A) p

  move-compose : ∀ {a} {A : World → Type a} {x y z}
    (p : x ≡ y) (q : y ≡ z) (t : Program A x) → move (p ∙ q) t ≡ move q (move p t)
  move-compose {A = A} = substComposite (Program A)

  move² : ∀ {a} {A : World → Type a} {x y} {p q : x ≡ y}
    → p ≡ q → (t : Program A x) → move p t ≡ move q t
  move² h t i = move (h i) t

  -- Track the actual reply sequence and the output at its dependent type
  -- through a path of open programs, even when the world is changing.
  module _ {a} {A : World → Type a} {x y} {p : Program A x} {q : Program A y}
           (worlds : x ≡ y) (programs : PathP (λ i → Program A (worlds i)) p q)
           (ρ : Play p) where
    moved-play : Play q
    moved-play = transport (λ i → Play (programs i)) ρ

    receipt-path : PathP (λ i → Play (programs i)) ρ moved-play
    receipt-path = transport-filler (λ i → Play (programs i)) ρ

    end-path : end p ρ ≡ end q moved-play
    end-path i = end (programs i) (receipt-path i)

    value-path : PathP (λ i → A (end-path i)) (value p ρ) (value q moved-play)
    value-path i = value (programs i) (receipt-path i)
