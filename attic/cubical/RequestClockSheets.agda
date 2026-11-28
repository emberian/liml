{-# OPTIONS --cubical --safe --guardedness #-}
module RequestClockSheets where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; _∙ₑ_; invEq; retEq; fiber)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Univalence using (ua; uaIdEquiv; univalenceIso; pathToEquiv; uaβ)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.HITs.S1.Base as C using (S¹; base; loop)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Unit.Base using (tt*)
import ResidentLanguage
import RequestConversion
import GlobularObservation as Glob
import PureLambdaFullCoherence
import PureLambdaSyntax as L

-- A key names a small reply type. A saved resident asks at that type,
-- waits for any independently supplied inhabitant and returns it at the
-- same destination. Thus an identity key clock replays an actual request.
Key = Type₀
Reply : Key → Type₁
Reply q = Lift {j = ℓ-suc ℓ-zero} q
gate : Key → Key → Key
gate x _ = x
module M = ResidentLanguage.Machine Key Reply gate
module P = M.P
module R = RequestConversion.At Key Reply gate

screen : Key → P.Program Reply S¹
screen q = P.call (q , lift base , λ _ → q) P.ret

reads : (q : Key) (v : q) → lower (P.value (screen q) (lift v , tt*)) ≡ v
reads q v = refl

-- Walking around the circle rotates the identity equivalence through a
-- whole family of automorphisms. Univalence turns the walk into a sheet
-- whose four boundary routes are identity on the one key S¹.
rotate : S¹ → S¹ ≃ S¹
rotate z = (z C.·_) , C.rotIsEquiv z

private
  right-unit : (z : S¹) → z C.· base ≡ z
  right-unit base = refl
  right-unit (loop i) = refl

  surface : (idEquiv S¹ ≡ idEquiv S¹) ≃
    (refl {x = S¹} ≡ refl)
  surface = congEquiv (isoToEquiv (invIso univalenceIso))
    ∙ₑ pathToEquiv (λ i → uaIdEquiv {A = S¹} i ≡ uaIdEquiv i)

  surface-unit : fst surface refl ≡ refl
  surface-unit = fromPathP {A = λ i → uaIdEquiv {A = S¹} i ≡ uaIdEquiv i} (λ _ → refl)

  winding : idEquiv S¹ ≡ idEquiv S¹ → ℤ
  winding q = C.winding (cong (λ e → fst e base) q)

sheet : ℤ → refl {x = S¹} ≡ refl
sheet n = fst surface (cong rotate (C.intLoop n))

read-sheet : refl {x = S¹} ≡ refl → ℤ
read-sheet q = winding (invEq surface q)

reads-sheet : (n : ℤ) → read-sheet (sheet n) ≡ n
reads-sheet n = cong winding (retEq surface (cong rotate (C.intLoop n)))
  ∙ cong C.winding (λ i j → right-unit (C.intLoop n j) i)
  ∙ C.windingℤLoop n

zero-sheet : sheet (pos 0) ≡ refl
zero-sheet = surface-unit

-- The reader first projects the resident's request key, then probes the
-- resulting motion of equivalences at the actual circle reply 'base'.
-- All integer-valued sheets have the same suspended call and four identical
-- boundary routes. Distinct integers give distinct full program 2-cells.
ProgramSheet = refl {x = screen S¹} ≡ refl

suspend : ℤ → ProgramSheet
suspend n = cong (cong screen) (sheet n)

read-program : ProgramSheet → ℤ
read-program q = read-sheet (cong (cong (R.request-key S¹)) q)

reads-program : (n : ℤ) → read-program (suspend n) ≡ n
reads-program = reads-sheet

separates : (n m : ℤ) → suspend n ≡ suspend m → n ≡ m
separates n m eq = sym (reads-program n) ∙ cong read-program eq ∙ reads-program m

-- Replay the continuation itself. At the identity equivalence, its Ua
-- clock is canonically the identity route. Across the rotation sheet
-- the independently supplied base reply traces a measurable output loop.
framed : S¹ ≃ S¹ → screen S¹ ≡ screen S¹
framed e = cong screen (ua e)

LiveSheet = framed (idEquiv S¹) ≡ framed (idEquiv S¹)

live : ℤ → LiveSheet
live n = cong framed (cong rotate (C.intLoop n))

finish : (q : Key) → P.Play (screen q) → q
finish q π = lower (P.value (screen q) π)

delivered : screen S¹ ≡ screen S¹ → S¹
delivered route = finish S¹ (subst P.Play route (lift base , tt*))

private
  output-line : (z : S¹) → delivered (framed (rotate z)) ≡ z
  output-line z = sym (substCommSlice (λ q → P.Play (screen q)) (λ q → q) finish
                          (ua (rotate z)) (lift base , tt*))
                ∙ uaβ (rotate z) base ∙ right-unit z

delivered-loop : LiveSheet → base ≡ base
delivered-loop surface = subst (λ z → z ≡ z) (output-line base) (cong delivered surface)

read-delivery : LiveSheet → ℤ
read-delivery surface = C.winding (delivered-loop surface)

delivers : (n : ℤ) → read-delivery (live n) ≡ n
delivers n = cong C.winding (fromPathP {A = λ i → output-line base i ≡ output-line base i}
                              (λ i j → output-line (C.intLoop n j) i))
             ∙ C.windingℤLoop n

at-identity : (n : ℤ) →
  subst (λ r → r ≡ r) (cong (cong screen) uaIdEquiv) (live n) ≡ suspend n
at-identity n = substCommSlice (λ p → p ≡ p) (λ p → cong screen p ≡ cong screen p)
  (λ _ → cong (cong screen)) uaIdEquiv (cong ua (cong rotate (C.intLoop n)))

-- This applies to ANY retained syntax chart over the current protocol
-- cut whose certificates form a set. A nonzero sheet is observed by
-- the resident but cannot be supplied by a filler in that chart.
module Chart {ℓ} (X : Type ℓ) (setX : isSet X) (decode : X → Key) (old : X)
  (here : decode old ≡ S¹) where
  project : (refl {x = old} ≡ refl) → refl {x = S¹} ≡ refl
  project q = subst (λ z → refl {x = z} ≡ refl) here (cong (cong decode) q)

  project-unit : project refl ≡ refl
  project-unit = fromPathP {A = λ i → refl {x = here i} ≡ refl} (λ _ → refl)

  retains : (q : refl {x = S¹} ≡ refl) → fiber project q ≃ (project refl ≡ q)
  retains q = Σ-contractFst (refl , isProp→isSet (setX old old) refl refl refl)

  admitted : (n : ℤ) → fiber project (sheet n) → pos 0 ≡ n
  admitted n witness = sym (reads-sheet (pos 0)) ∙ cong read-sheet
    (zero-sheet ∙ sym project-unit ∙ fst (retains (sheet n)) witness) ∙ reads-sheet n

  pay : (n : ℤ) → pos 0 ≡ n → fiber project (sheet n)
  pay n e = refl , project-unit ∙ sym zero-sheet ∙ cong sheet e

-- Specialize the chart to the actual representation of a free resident
-- key evaluated at S¹. All integer sheets still exist in the program.
module H = PureLambdaFullCoherence.Model Key Key
private
  env : H.C.D.Env (L.∅ L.▻ L.key)
  env L.vz = S¹
  env (L.vs ())
  w : H.C.World
  w = _ , env
  name : H.Graph w L.key
  name = S¹ , H.reify L.key (H.context env L.vz)
module Generated = Chart (H.Graph w L.key) (H.graphSet w L.key) fst name refl

-- For any higher parallel boundary and chosen generated filler the
-- complete space of ways to retain it is a path to its interpretation.
higher : (n : ℕ) (b : Glob.Boundary (suc n) (H.Graph w L.key))
  (written : Glob.Cell (suc n) (H.Graph w L.key) b)
  (observed : Glob.Cell (suc n) Key (Glob.image (suc n) fst b)) →
  fiber (Glob.act (suc n) fst b) observed ≃ (Glob.act (suc n) fst b written ≡ observed)
higher = Glob.retain fst (H.graphSet w L.key)
