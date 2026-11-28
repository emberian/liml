{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.List using (List; discreteList)
open import Cubical.Data.Maybe using (Maybe; nothing; just; map-Maybe; just-inj; ¬nothing≡just)
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Relation.Nullary using (yes; no)
import PureLambdaSyntax as L
import PureLambdaCompare
import PureLambdaDiscrete as V
import GenerativeKeyCursorCodec as Words
import GenerativeWire as W

private
  module S = PureLambdaCompare.Shape
  variable
    Γ : L.Ctx
    a : L.Ty

  -- The normal grammar already knows the input arity of each binder
  -- and both arities of a pair. Use one fixed wire marker in their
  -- annotation slots. An elimination keeps its hidden argument arity.
  code : S.Tree → W.RawTerm
  code (S.leaf i) = W.slotW i
  code (S.binder t) = W.lamW W.nameW (code t)
  code (S.pairTree x y) = W.pairW W.nameW (code x) (code y)
  code (S.appTree a f x) = W.appW a (code f) (code x)
  code (S.firstTree b p) = W.firstW b (code p)
  code (S.secondTree a p) = W.secondW a (code p)

  lift₂ : {A B C : Type} → (A → B → C) → Maybe A → Maybe B → Maybe C
  lift₂ f (just x) (just y) = just (f x y)
  lift₂ _ _ _ = nothing

  slot : ∀ {Γ a i} → W.Read (L.Var Γ a) (λ v → V.varIndex v ≡ i) → Maybe (L.Ne Γ a)
  slot W.miss = nothing
  slot (W.hit v _) = just (L.head v)

  slot-same : ∀ {Γ a i} {v : L.Var Γ a}
    (r : W.Read (L.Var Γ a) (λ w → V.varIndex w ≡ i)) →
    W.Same r v → slot r ≡ just (L.head v)
  slot-same W.miss p = Empty.rec p
  slot-same (W.hit _ _) p = cong (λ v → just (L.head v)) p

  mutual
    normalTree : (Γ : L.Ctx) (a : L.Ty) → W.RawTerm → Maybe (L.Nf Γ a)
    normalTree Γ L.key t = map-Maybe L.atomK (neutralTree Γ L.key t)
    normalTree Γ L.ticket t = map-Maybe L.atomT (neutralTree Γ L.ticket t)
    normalTree Γ (a L.⇒ b) (W.lamW W.nameW x) =
      map-Maybe L.abs (normalTree (Γ L.▻ a) b x)
    normalTree Γ (a L.⊗ b) (W.pairW W.nameW x y) =
      lift₂ L.pairN (normalTree Γ a x) (normalTree Γ b y)
    normalTree _ _ _ = nothing

    neutralTree : (Γ : L.Ctx) (a : L.Ty) → W.RawTerm → Maybe (L.Ne Γ a)
    neutralTree Γ a (W.slotW n) = slot (W.lookupW Γ a n)
    neutralTree Γ b (W.appW a f x) = lift₂ L._·_ (neutralTree Γ (a L.⇒ b) f) (normalTree Γ a x)
    neutralTree Γ a (W.firstW b t) = map-Maybe L.firstN (neutralTree Γ (a L.⊗ b) t)
    neutralTree Γ b (W.secondW a t) = map-Maybe L.secondN (neutralTree Γ (a L.⊗ b) t)
    neutralTree _ _ _ = nothing

  mutual
    normal-tree-round : (n : L.Nf Γ a) → normalTree Γ a (code (S.tree n)) ≡ just n
    normal-tree-round (L.atomK x) = cong (map-Maybe L.atomK) (neutral-tree-round x)
    normal-tree-round (L.atomT x) = cong (map-Maybe L.atomT) (neutral-tree-round x)
    normal-tree-round (L.abs x) = cong (map-Maybe L.abs) (normal-tree-round x)
    normal-tree-round (L.pairN x y) = cong₂ (lift₂ L.pairN) (normal-tree-round x) (normal-tree-round y)

    neutral-tree-round : (n : L.Ne Γ a) → neutralTree Γ a (code (S.spine n)) ≡ just n
    neutral-tree-round {Γ} {a} (L.head v) = slot-same (W.lookupW Γ a (V.varIndex v)) (W.lookup-round v)
    neutral-tree-round (f L.· x) = cong₂ (lift₂ L._·_) (neutral-tree-round f) (normal-tree-round x)
    neutral-tree-round (L.firstN p) = cong (map-Maybe L.firstN) (neutral-tree-round p)
    neutral-tree-round (L.secondN p) = cong (map-Maybe L.secondN) (neutral-tree-round p)

  -- Keep the receiver's exact words. A successful parse certifies their
  -- canonical encoding, and every canonical encoding is accepted.
  module Strict {A : Type} (emit : A → S.Tree) (read : W.RawTerm → Maybe A)
    (read-round : (n : A) → read (code (emit n)) ≡ just n) where

    encode : A → List ℕ
    encode n = Words.encode (code (emit n))

    decode : Maybe W.RawTerm → Maybe A
    decode nothing = nothing
    decode (just t) = read t

    check : (ws : List ℕ) → Maybe A → Maybe (Σ[ n ∈ A ] encode n ≡ ws)
    check _ nothing = nothing
    check ws (just n) with discreteList discreteℕ (encode n) ws
    ... | yes eq = just (n , eq)
    ... | no _ = nothing

    opening : (ws : List ℕ) → Maybe (Σ[ n ∈ A ] encode n ≡ ws)
    opening ws = check ws (decode (Words.decode ws))

    parse : List ℕ → Maybe A
    parse ws = map-Maybe fst (opening ws)

    exact : (ws : List ℕ) (n : A) → parse ws ≡ just n → encode n ≡ ws
    exact ws n with opening ws
    ... | nothing = λ e → Empty.rec (¬nothing≡just e)
    ... | just (m , q) = λ e → sym (cong encode (just-inj m n e)) ∙ q

    round : (n : A) → parse (encode n) ≡ just n
    round n = cong (λ t → map-Maybe fst (check (encode n) t))
      (cong decode (Words.round-trip (code (emit n))) ∙ read-round n) ∙ self
      where
      self : map-Maybe fst (check (encode n) (just n)) ≡ just n
      self with discreteList discreteℕ (encode n) (encode n)
      ... | yes _ = refl
      ... | no refute = Empty.rec (refute refl)

  module Norm (Γ : L.Ctx) (a : L.Ty) = Strict (S.tree {Γ} {a}) (normalTree Γ a) normal-tree-round
  module Neut (Γ : L.Ctx) (a : L.Ty) = Strict (S.spine {Γ} {a}) (neutralTree Γ a) neutral-tree-round

normal : L.Nf Γ a → List ℕ
normal {Γ} {a} = Norm.encode Γ a

neutral : L.Ne Γ a → List ℕ
neutral {Γ} {a} = Neut.encode Γ a

open Norm public using (parse; exact)
open Neut public renaming (parse to parseNeutral; exact to exactNeutral) using ()

round : (n : L.Nf Γ a) → parse Γ a (normal n) ≡ just n
round {Γ} {a} = Norm.round Γ a

roundNeutral : (n : L.Ne Γ a) → parseNeutral Γ a (neutral n) ≡ just n
roundNeutral {Γ} {a} = Neut.round Γ a
