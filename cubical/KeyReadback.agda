{-# OPTIONS --cubical --safe --guardedness #-}
module KeyReadback where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Equiv using (propBiimpl→Equiv)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Data.Unit using (Unit; tt; tt*; Unit*; isPropUnit)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as Tr
import ReflectedCalculus

-- Relative ground normal forms. The signature may present a space of
-- atomic keys. Congruence at a gate must preserve that space's paths.
module Ground {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCalculus.Syntax Atom Edge
  data Tree : Type ℓ where
    leaf : Atom → Tree
    join : Tree → Tree → Tree
    rename : (a b : Atom) → Edge a b → leaf a ≡ leaf b

  module Model = S.Model Tree (λ _ → Unit*) join leaf rename
  read : S.Key S.empty → Tree
  read q = Model.val-key q tt*

  quoteKey : ∀ {Γ} → Tree → S.Key Γ
  quoteKey (leaf a) = S.atom a
  quoteKey (join l r) = S.gate (quoteKey l) (quoteKey r)
  quoteKey (rename a b e i) = S.equate a b e i

  read-quote : (n : Tree) → read (quoteKey n) ≡ n
  read-quote (leaf a) = refl
  read-quote (join l r) i = join (read-quote l i) (read-quote r i)
  read-quote (rename a b e j) i = rename a b e j

  -- All generated equations can be replayed. A derivation in the larger
  -- calculus between quoted trees also reflects to equality in Tree.
  -- Truncation is used only to classify existence; keep read/quoteKey
  -- on untruncated paths when observation of the derivation is required.
  recover : ∀ {l r} → quoteKey {S.empty} l ≡ quoteKey r → l ≡ r
  recover {l} {r} d = sym (read-quote l) ∙ cong read d ∙ read-quote r

  complete-ground : (l r : Tree) → Tr.∥ l ≡ r ∥₁ ≃
                Tr.∥ quoteKey {S.empty} l ≡ quoteKey r ∥₁
  complete-ground l r = propBiimpl→Equiv Tr.isPropPropTrunc Tr.isPropPropTrunc
                          (Tr.map (cong quoteKey)) (Tr.map recover)

-- Even two ground names can encode an unsolved proposition if the
-- signature allows arbitrary higher edges. This characterizes exactly
-- which proposition the alleged uniform decision procedure would decide.
module Binary (P : Type₀) (prop : isProp P) where
  module G = Ground Bool (λ _ _ → P)
  open G
  private
    family : Bool → Type₀
    family false = Unit
    family true = P

    edge-family : (a b : Bool) → P → family a ≡ family b
    edge-family false false p = refl
    edge-family true true p = refl
    edge-family false true p = hPropExt isPropUnit prop (λ _ → p) (λ _ → tt)
    edge-family true false p = sym (edge-family false true p)

    observe : Tree → Type₀
    observe (leaf a) = family a
    observe (join l r) = observe r
    observe (rename a b e i) = edge-family a b e i

  Converts = S.atom {S.empty} false ≡ S.atom true

  recover-proposition : Converts → P
  recover-proposition path = subst observe (cong read path) tt

  closed-key-criterion : Tr.∥ Converts ∥₁ ≃ P
  closed-key-criterion = propBiimpl→Equiv Tr.isPropPropTrunc prop
    (Tr.rec prop recover-proposition) (λ p → Tr.∣ S.equate false true p ∣₁)

  decision-cost : Dec Tr.∥ Converts ∥₁ → Dec P
  decision-cost (yes p) = yes (Tr.rec prop recover-proposition p)
  decision-cost (no refute) = no (λ p → refute Tr.∣ S.equate false true p ∣₁)

-- A deployable signature can expose decidable names and attach clocks
-- to them. Then component normalization is computable while the routes
-- over the same normal name can still act differently on a reply.
module Named {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
    (name-eq : (a b : Atom) → Dec (a ≡ b))
    (stationary : (a b : Atom) → Edge a b → a ≡ b) where
  module G = Ground Atom Edge
  open G
  data Shape : Type ℓ where
    name : Atom → Shape
    fork : Shape → Shape → Shape

  shape : Tree → Shape
  shape (leaf a) = name a
  shape (join l r) = fork (shape l) (shape r)
  shape (rename a b e i) = name (stationary a b e i)

  pin : Shape → Tree
  pin (name a) = leaf a
  pin (fork l r) = join (pin l) (pin r)

  component : (n : Tree) → Tr.∥ n ≡ pin (shape n) ∥₁
  component (leaf a) = Tr.∣ refl ∣₁
  component (join l r) = Tr.map2 (λ u v → cong₂ join u v) (component l) (component r)
  component (rename a b e i) = isProp→PathP
    {B = λ j → Tr.∥ rename a b e j ≡ pin (shape (rename a b e j)) ∥₁}
    (λ _ → Tr.isPropPropTrunc) (component (leaf a)) (component (leaf b)) i

  private
    left right : Shape → Shape
    left (name a) = name a
    left (fork l r) = l
    right (name a) = name a
    right (fork l r) = r

    atomAt : Atom → Shape → Atom
    atomAt _ (name a) = a
    atomAt d (fork l r) = d

    terminal : Shape → Bool
    terminal (name _) = true
    terminal (fork _ _) = false

    open import Cubical.Data.Bool using (true≢false)
    open import Cubical.Relation.Nullary.Properties using (Discrete→isSet)

  compare : (l r : Shape) → Dec (l ≡ r)
  compare (name a) (name b) with name-eq a b
  ... | yes p = yes (cong name p)
  ... | no apart = no (λ p → apart (cong (atomAt a) p))
  compare (name _) (fork _ _) = no (λ p → true≢false (cong terminal p))
  compare (fork _ _) (name _) = no (λ p → true≢false (cong terminal (sym p)))
  compare (fork l r) (fork l′ r′) with compare l l′ | compare r r′
  ... | yes p | yes q = yes (cong₂ fork p q)
  ... | no apart | _ = no (λ p → apart (cong left p))
  ... | yes _ | no apart = no (λ p → apart (cong right p))

  key-components : (l r : Tree) →
    Tr.∥ quoteKey {S.empty} l ≡ quoteKey r ∥₁ ≃ (shape l ≡ shape r)
  key-components l r = propBiimpl→Equiv Tr.isPropPropTrunc (Discrete→isSet compare _ _)
    (Tr.rec (Discrete→isSet compare _ _) (λ e → cong shape (recover {l} {r} e)))
    (λ eq → Tr.map2 (λ u v → cong quoteKey (u ∙ cong pin eq ∙ sym v))
                    (component l) (component r))

  decide-ground : (l r : Tree) → Dec Tr.∥ quoteKey {S.empty} l ≡ quoteKey r ∥₁
  decide-ground l r with compare (shape l) (shape r)
  ... | yes eq = yes (Tr.map2 (λ u v → cong quoteKey (u ∙ cong pin eq ∙ sym v))
                               (component l) (component r))
  ... | no apart = no (λ path → apart (fst (key-components l r) path))

-- A single generated signature exercises the decision procedure and a
-- resident reading an arbitrary integer winding. Normalizing this key
-- preserves every signed offset as a possible choice of derivation.
module OneClock where
  open import Cubical.Data.Sigma.Base using (_×_)
  open import Cubical.Data.Int using (ℤ; _+_)
  open import Cubical.Data.Unit.Base using (tt*)
  open import Cubical.Relation.Nullary.Properties using (Discrete→isSet)
  import Cubical.HITs.S1.Base as Circle
  import ReflectedWinding as W
  import InternalClock as Internal
  module N = Named Unit (λ _ _ → Unit) (λ a b → yes (isPropUnit a b)) (λ a b _ → isPropUnit a b)
  module G = N.G
  module I = Internal.ClockRoundtrip.At W.S.empty tt*

  canonical : W.S.Key W.S.empty → N.Shape
  canonical q = N.shape (G.read q)

  clock-cover : (n : ℤ) → Σ[ p ∈ (W.Closed.origin ≡ W.Closed.origin) ]
    ((cong canonical p ≡ refl) × (W.Closed.turns p ≡ n) ×
     ((z : ℤ) → subst Circle.helix (W.M.val (I.received n) tt*) z ≡ z + n))
  clock-cover n = W.Closed.replay n ,
    Discrete→isSet N.compare _ _ _ _ ,
    W.Closed.count-replay n , I.observed n
