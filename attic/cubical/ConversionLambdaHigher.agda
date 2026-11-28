{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionLambdaHigher where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (HLevel; isOfHLevel; isOfHLevelRetract)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Empty.Base using (⊥; ⊥*; rec*)
open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ; _+_)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import Cubical.HITs.S1.Base as Circle
import ConversionLambda
import ConversionLambdaNormal
import ConversionLambdaCertificates
import ConversionLambdaInterpretation

-- Split a binary application across a captured variable and a fresh
-- argument. The constant can vary over an arbitrary pointed type.
module Family {ℓ} (X : Type ℓ) (fallback : X) where
  Base = Unit* {ℓ}
  open ConversionLambda.Over Base using (Sort; ground; _⇒_; ε; _▻_; top; pop)

  G = ground tt*

  data Op : Sort → Type ℓ where
    binary : X → Op (G ⇒ G ⇒ G)

  module N = ConversionLambdaNormal.For Base Op using (Term; var; con; app; lam; Ne; Nf; _·_; head; ncon; atom; abs; nf; _≈_; embed)
  open N

  Γ = ε ▻ G
  Body = Term Γ (G ⇒ G)
  Form = Nf Γ (G ⇒ G)

  -- (λf. f x) c: β supplies the selected constant to the captured
  -- application, then η introduces a binder for the outstanding argument.
  source : X → Body
  source a = app (lam (app (var top) (var (pop top)))) (con (binary a))

  normal : X → Form
  normal a = nf (source a)

  computes : (a : X) → normal a ≡ abs (atom ((ncon (binary a) · atom (head (pop top))) · atom (head top)))
  computes a = refl

  private
    parameter : ∀ {A} → Op A → X
    parameter (binary a) = a

    spine : ∀ {Δ A} → Ne Δ A → X
    spine (head _) = fallback
    spine (ncon op) = parameter op
    spine (n · _) = spine n

    under-binders : ∀ {Δ A} → Nf Δ A → X
    under-binders (atom n) = spine n
    under-binders (abs n) = under-binders n

  inspect : Form → X
  inspect = under-binders

  recovers : (a : X) → inspect (normal a) ≡ a
  recovers a = refl

  level-required : (n : HLevel) → isOfHLevel n Form → isOfHLevel n X
  level-required n = isOfHLevelRetract n normal inspect recovers

  target : X → Body
  target a = N.embed (normal a)

  private
    is-app : ∀ {Δ A} → Term Δ A → Bool
    is-app (var _) = false
    is-app (con _) = false
    is-app (lam _) = false
    is-app (app _ _) = true

  distinct-syntax : (a b : X) → source a ≡ target b → ⊥
  distinct-syntax a b eq = true≢false (cong is-app eq)

module Clock where
  open Family Circle.S¹ Circle.base
  open N using (_≈_; nf)
  start done : Body
  start = source Circle.base
  done = target Circle.base

  private
    module C = ConversionLambdaCertificates.For Base Op using (itinerary)
    module Endpoints = ConversionLambdaCertificates.For.Between Base Op start done
      using (record-path; replay-path; replay-evidence)

  ClockPath = nf start ≡ nf done

  -- The source begins with an application and the target with a lambda.
  -- Both normalize to the same open eta-long form. Its head can still
  -- wind by any signed number of turns before reaching that endpoint.
  write : ℤ → ClockPath
  write z i = normal (Circle.intLoop z i)

  read : ClockPath → ℤ
  read p = Circle.winding (cong inspect p)

  exact : (z : ℤ) → read (write z) ≡ z
  exact = Circle.windingℤLoop

  abstract
    receipt : ℤ → start ≈ done
    receipt z = Endpoints.record-path (write z)

    replay : (z : ℤ) → C.itinerary {t = start} {u = done} (receipt z) ≡ write z
    replay z = Endpoints.replay-path (write z)

    evidence : ∀ {ℓ} (P : Form → Type ℓ) (z : ℤ) (cell : P (normal Circle.base)) →
      subst P (C.itinerary {t = start} {u = done} (receipt z)) cell ≡ subst P (write z) cell
    evidence P z cell = Endpoints.replay-evidence P (write z) cell

  inspect-receipt : start ≈ done → ℤ
  inspect-receipt e = read (C.itinerary {t = start} {u = done} e)

  receipt-winding : (z : ℤ) → inspect-receipt (receipt z) ≡ z
  receipt-winding z = cong read (replay z) ∙ exact z

  different-certificates : (z w : ℤ) → receipt z ≡ receipt w → z ≡ w
  different-certificates z w eq =
    sym (receipt-winding z) ∙ cong inspect-receipt eq ∙ receipt-winding w

  forms-have-higher-paths : isSet Form → ⊥
  forms-have-higher-paths set = 0≢1-ℤ (sym (exact (pos 0)) ∙
    cong read (set _ _ (write (pos 0)) (write (pos 1))) ∙ exact (pos 1))

  conversion-carries-data : isProp (start ≈ done) → ⊥
  conversion-carries-data squash = 0≢1-ℤ (different-certificates (pos 0) (pos 1) (squash _ _))

  -- A continuation stores a coordinate in the helix over the selected
  -- head. Replaying the receipt advances that slot by its signed winding.
  Slot : Form → Type₀
  Slot n = Circle.helix (inspect n)

  resume : (z : ℤ) → subst Slot (C.itinerary {t = start} {u = done} (receipt z)) (pos 0) ≡ z
  resume z = evidence Slot z (pos 0) ∙ exact z

  resume-from : (initial turns : ℤ) →
    subst Slot (C.itinerary {t = start} {u = done} (receipt turns)) initial ≡ initial + turns
  resume-from initial turns =
    evidence Slot turns initial
    ∙ cong (subst Circle.helix (Circle.intLoop turns)) (sym (Circle.windingℤLoop initial))
    ∙ sym (substComposite Circle.helix (Circle.intLoop initial) (Circle.intLoop turns) (pos 0))
    ∙ cong Circle.winding (Circle.intLoop-hom initial turns)
    ∙ Circle.windingℤLoop (initial + turns)

-- A path can also move the *sort* of a constant. Here the primitive
-- payloads form an arbitrary family over ground sorts, so their fibers
-- need not admit a single global default.
module Moving {ℓ} (World : Type ℓ) (F : World → Type ℓ) where
  open ConversionLambda.Over World using (Sort; ground; _⇒_; ε; top)

  Primitive : Sort → Type ℓ
  Primitive (ground w) = F w
  Primitive (A ⇒ B) = ⊥*

  open ConversionLambdaNormal.For World Primitive using (con; var; lam; app; embed; nf; Nf)

  Form : World → Type ℓ
  Form w = Nf ε (ground w)

  store : (w : World) → F w → Form w
  store w value = nf (app {A = ground w} (lam (var top)) (con {A = ground w} value))

  -- Interpret all binders and neutrals in the ordinary function-space
  -- model, with primitive cells interpreted by their own payload.
  private
    module I = ConversionLambdaInterpretation.For World Primitive using (Val)
    meaning : ∀ {A} → Primitive A → I.Val F A
    meaning {ground _} v = v
    meaning {_ ⇒ _} = rec*
    module Model = ConversionLambdaInterpretation.For.Model World Primitive F (λ {A} → meaning {A}) using (eval)

  read : (w : World) → Form w → F w
  read w n = Model.eval (embed n) tt*

  read-store : (w : World) (v : F w) → read w (store w v) ≡ v
  read-store w v = refl

  carry : ∀ {x y} (p : x ≡ y) (v : F x) →
    subst Form p (store x v) ≡ store y (subst F p v)
  carry p v = fromPathP (λ i → store (p i) (subst-filler F p v i))

module MovingClock where
  module M = Moving Circle.S¹ Circle.helix

  -- The typed snapshot travels around a loop of sorts ending at base.
  -- Reading the resulting normal form gives the reached helix coordinate.
  coordinate : (z : ℤ) → M.read Circle.base
    (subst M.Form (Circle.intLoop z) (M.store Circle.base (pos 0))) ≡ z
  coordinate z = cong (M.read Circle.base) (M.carry (Circle.intLoop z) (pos 0)) ∙ Circle.windingℤLoop z
