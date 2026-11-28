{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedCellularTransferExample where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (notEq; true≢false; false≢true)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥)
import ReflectedCellularTransport
import ReflectedTermTransport

module Construction {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module U = ReflectedCellularTransport.Language Atom Edge
  module Cast = ReflectedTermTransport.Language Atom Edge
  module S = U.S
  module L = U.L

  -- The faces and steps have the same label type. A face labelled b
  -- attaches a square with b on all four sides. Its representing square
  -- remains a genuine generator of the fiber.
  diagonal : (Γ : L.Con) (v : L.Ty Γ) (b : L.Ty (Γ L.▻ v)) → U.Frame
  diagonal Γ v b = U.frame Γ (S.present v b b L.var L.var L.var L.var)

  apply-variable : ∀ {Γ Δ} (b : L.Ty Γ) (σ : L.Sub Δ Γ) (x : L.Tm Δ (L.pull b σ)) →
    U.apply {a = b} {b = b} L.var σ x ≡ x
  apply-variable b σ x = Cast.cast-path (L.project-type b σ x) (L.inst-var b σ x)

  module Into {s : U.Frame} {Γ : L.Con} {v : L.Ty Γ} {b : L.Ty (Γ L.▻ v)}
    (l : U.Labels s (diagonal Γ v b)) where

    read-side : U.new-side l L.var ≡ U.on-face l
    read-side = cong (Cast.cast (sym p)) (apply-variable b (U.face-cut-map l) (U.new-face l))
      ∙ Cast.uncast p (U.on-face l)
      where p = L.ty-comp b (U.cut l) L.weaken

    -- A resident already proving that its old boundary receives the
    -- chosen face label supplies precisely the required source term.
    match : (a : S.Boundary (U.decl s)) →
      L.Tm (U.face-cut s) (L.idT (U.SideType l) (U.old-side l a) (U.on-face l)) →
      U.Match l a L.var
    match a p = U.certify l a L.var
      (Cast.cast (cong (L.idT (U.SideType l) (U.old-side l a)) (sym read-side)) p)

  -- Arbitrary vertex/parameter changes and arbitrary written operations
  -- on step labels extend to maps of these freely generated squares.
  transfer : ∀ {Γ Δ} {u : L.Ty Γ} {v : L.Ty Δ}
    {a : L.Ty (Γ L.▻ u)} {b : L.Ty (Δ L.▻ v)}
    (c : L.Sub (Γ L.▻ u) (Δ L.▻ v)) (f : U.Operation a (L.pull b c)) →
    U.Transfer (diagonal Γ u a) (diagonal Δ v b)
  transfer {Γ} {Δ} {u} {v} {a} {b} c f = U.carry labels boundary boundary boundary boundary
    where
    labels : U.Labels (diagonal Γ u a) (diagonal Δ v b)
    labels = U.labels c f (U.apply f L.weaken L.var)
    boundary = Into.match labels L.var (L.same (U.on-face labels))

  -- Re-present any target after changing its vertex telescope and its
  -- face labels. Each of its four existing boundary programs is run on
  -- the new face. They need not coincide or return a constant step.
  module Reindex (t : U.Frame) (Γ : L.Con) (v : L.Ty Γ)
    (c : L.Sub (Γ L.▻ v) (U.vertices t)) (face : L.Ty (Γ L.▻ v))
    (f : U.Operation face (L.pull (U.faces t) c)) where
    private
      a = L.pull (U.steps t) c
      ctx = (Γ L.▻ v) L.▻ face
      along = L.comp c (L.weaken {a = face})

    boundary : S.Boundary (U.decl t) → L.Tm ctx (L.pull a L.weaken)
    boundary side = Cast.cast (sym (L.ty-comp (U.steps t) c L.weaken))
      (U.apply side along (Cast.cast (L.ty-comp (U.faces t) c L.weaken) f))

    source : U.Frame
    source = U.frame Γ (S.present v a face (boundary (S.south (U.decl t)))
      (boundary (S.north (U.decl t))) (boundary (S.west (U.decl t))) (boundary (S.east (U.decl t))))

    labels : U.Labels source t
    labels = U.labels c L.var f

    agrees : (side : S.Boundary (U.decl t)) → U.Match labels (boundary side) side
    agrees side = U.certify labels (boundary side) side
      (Cast.cast (cong (L.idT (U.SideType labels) (U.old-side labels (boundary side)))
        (apply-variable a L.weaken (boundary side))) (L.same (U.old-side labels (boundary side))))

    carry : U.Transfer source t
    carry = U.carry labels (agrees (S.south (U.decl t))) (agrees (S.north (U.decl t)))
      (agrees (S.west (U.decl t))) (agrees (S.east (U.decl t)))

module TwoClocks where
  module E = Construction Bool (λ _ _ → ⊥)
  open E using (module L; module S; module U)

  params = L.empty
  vertex = L.name params
  scope = params L.▻ vertex
  label = L.name scope
  clock = E.diagonal params vertex label

  -- Both label substitutions are written in the reflected language.
  -- This cut selects the true vertex and maps both source steps to true.
  choose-vertex : L.Sub scope scope
  choose-vertex = L.extend-sub L.terminal (L.inst (L.key (L.atom true)) L.terminal)

  choose-step : U.Operation label (L.pull label choose-vertex)
  choose-step = L.inst (L.inst (L.key (L.atom true)) choose-vertex) L.weaken

  change : U.Transfer clock clock
  change = E.transfer choose-vertex choose-step

  module V = U.Model Bool (λ _ → Unit*) (λ _ q → q) (λ b → b) (λ _ _ ())
  module Walk = V.Carry change tt* false
  module Old = Walk.From
  module New = Walk.To

  new-vertex : fst (snd (V.execute (U.run change) (tt* , false , Old.point))) ≡ true
  new-vertex = refl

  new-step : (b : Bool) → Walk.step-map b ≡ true
  new-step b = refl

  new-face : (b : Bool) → Walk.face-map b ≡ true
  new-face b = V.application choose-step L.weaken L.var ((tt* , false) , b)

  -- This family ignores the vertex. It measures the generator alone:
  -- the false generator fixes a bit and the true generator flips it.
  action : Bool → Bool ≡ Bool
  action false = refl
  action true = notEq

  policy : New.Space → Type
  policy New.point = Bool
  policy (New.step b j) = action b j
  policy (New.face b i j) = compPath→Square {p = action b} {q = action b}
    {r = action b} {s = action b} refl i j

  archived-bit : transport (cong policy (New.step false)) true ≡ true
  archived-bit = refl

  regrafted-bit : transport (cong policy (cong Walk.map (Old.step false))) true ≡ false
  regrafted-bit = refl

  changes-loop : cong Walk.map (Old.step false) ≡ New.step false → ⊥
  changes-loop eq = false≢true (sym regrafted-bit ∙
    cong (λ p → transport (cong policy p) true) eq ∙ archived-bit)

  -- The archived policy cannot be reconstructed downstream. Any policy on
  -- the new cut assigns one action to the merged generator, whereas the
  -- old one gives its two preimages different actions on the same bit.
  no-descent : (Q : New.Space → Type) → (λ z → Q (Walk.map z)) ≡ policy → ⊥
  no-descent Q h = true≢false (cong (λ p → transport p true) (subst agrees h refl))
    where
    agrees : (Old.Space → Type) → Type₁
    agrees P = cong P (Old.step false) ≡ cong P (Old.step true)
