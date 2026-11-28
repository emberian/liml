{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRenamingReflection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.Nat using (predℕ; znots; snotz)
open import Agda.Builtin.Equality renaming (refl to rfl; _≡_ to _≐_)
import PureLambdaNormal as L
open import PureLambdaCompare using (module Shape)
open import PureLambdaDiscrete using (varIndex; varIndex-inj; sameIndex)
open import PureLambdaSubstitutions using (normalize-rename)
open import PureLambdaEquations using (nf-invariant)
open import PureLambdaSoundness using (readback-complete)
import GenerativeTelescope as G

private variable
  Γ Δ Θ : L.Ctx
  a b : L.Ty

Injective : L.Ren Γ Δ → Type
Injective {Γ = Γ} r = ∀ {a} (v w : L.Var Γ a) → r v ≡ r w → v ≡ w

wk-injective : Injective (L.wk {Γ = Γ} {A = a})
wk-injective _ _ p = varIndex-inj (cong predℕ (cong varIndex p))

private
  -- Two variables at the same numbered slot may have been presented at
  -- different arities. First recover their arity equality from that slot.
  index-injective : (r : L.Ren Γ Δ) → Injective r → (v : L.Var Γ a) (w : L.Var Γ b) →
    varIndex (r v) ≡ varIndex (r w) → varIndex v ≡ varIndex w
  index-injective {Γ = Γ} {a = a} {b = b} r h v w p = recover (Shape.ind (cong fst (sameIndex (r v) (r w) p))) w p
    where
    recover : ∀ {b} → a ≐ b → (w : L.Var Γ b) → varIndex (r v) ≡ varIndex (r w) → varIndex v ≡ varIndex w
    recover rfl w q = cong varIndex (h v w (varIndex-inj q))

  under-index : (r : L.Ren Γ Δ) → Injective r → (v : L.Var (Γ L.▻ a) b) →
    ∀ {d} (w : L.Var (Γ L.▻ a) d) → varIndex (L.liftR r v) ≡ varIndex (L.liftR r w) →
    varIndex v ≡ varIndex w
  under-index r h L.vz L.vz p = refl
  under-index r h L.vz (L.vs w) p = rec (znots p)
  under-index r h (L.vs v) L.vz p = rec (snotz p)
  under-index r h (L.vs v) (L.vs w) p = cong suc (index-injective r h v w (cong predℕ p))
    where open import Cubical.Data.Nat using (suc)

lift-injective : (r : L.Ren Γ Δ) → Injective r → Injective (L.liftR {A = a} r)
lift-injective r h v w p = varIndex-inj (under-index r h v w (cong varIndex p))

then-injective : (r : L.Ren Γ Δ) (s : L.Ren Δ Θ) → Injective r → Injective s → Injective (L.thenR r s)
then-injective r s h k v w p = h v w (k (r v) (r w) p)

-- Read the typed elimination tree of the target. Its application and
-- projection tags name even hidden arities. At each head we only need to
-- reflect equality of two *old* slots. Extra target slots may be uninhabited.
private
  mutual
    spine : (r : L.Ren Γ Δ) → Injective r → (u v : L.Ne Γ a) →
      Shape.Match (Shape.spine (L.renNe r u)) (Shape.spine (L.renNe r v)) → u ≡ v
    spine r h (L.head v) (L.head w) (Shape.leafM p) = cong L.head (h v w (varIndex-inj p))
    spine r h (f L.· x) (g L.· y) (Shape.binaryM rfl p q) =
      cong₂ L._·_ (spine r h f g p) (tree r h x y q)
    spine r h (L.firstN f) (L.firstN g) (Shape.unaryM rfl p) = cong L.firstN (spine r h f g p)
    spine r h (L.firstN f) (L.secondN g) (Shape.unaryM () p)
    spine r h (L.secondN f) (L.firstN g) (Shape.unaryM () p)
    spine r h (L.secondN f) (L.secondN g) (Shape.unaryM rfl p) = cong L.secondN (spine r h f g p)

    tree : (r : L.Ren Γ Δ) → Injective r → (u v : L.Nf Γ a) →
      Shape.Match (Shape.tree (L.renNf r u)) (Shape.tree (L.renNf r v)) → u ≡ v
    tree r h (L.atomK u) (L.atomK v) p = cong L.atomK (spine r h u v p)
    tree r h (L.atomT u) (L.atomT v) p = cong L.atomT (spine r h u v p)
    tree r h (L.abs u) (L.abs v) (Shape.unaryM rfl p) =
      cong L.abs (tree (L.liftR r) (lift-injective r h) u v p)
    tree r h (L.pairN m n) (L.pairN u v) (Shape.binaryM rfl p q) =
      cong₂ L.pairN (tree r h m u p) (tree r h n v q)

reflect-normal : (r : L.Ren Γ Δ) → Injective r → {u v : L.Nf Γ a} → L.renNf r u ≡ L.renNf r v → u ≡ v
reflect-normal r h {u} {v} p = tree r h u v (Shape.readPath (cong Shape.tree p))

reflect-term : (r : L.Ren Γ Δ) → Injective r → {s t : L.Term Γ a} →
  L.rename r s L.≈ L.rename r t → s L.≈ t
reflect-term r h {s} {t} p = readback-complete s t (reflect-normal r h {L.nf s} {L.nf t}
  (sym (normalize-rename r s) ∙ nf-invariant p ∙ normalize-rename r t))

reflect-family : (r : L.Ren Γ Δ) → Injective r → {A B : G.Ty Γ a} →
  G.renTy r A G.≅ G.renTy r B → A G.≅ B
reflect-family r h {G.name} {G.name} G.eq-name = G.eq-name
reflect-family r h {G.reply s} {G.reply t} (G.eq-reply e) = G.eq-reply (reflect-term r h e)
reflect-family r h {G.pi A B} {G.pi A′ B′} (G.eq-pi p q) =
  G.eq-pi (reflect-family r h {A} {A′} p) (reflect-family (L.liftR r) (lift-injective r h) {B} {B′} q)
reflect-family r h {G.sigma A B} {G.sigma A′ B′} (G.eq-sigma p q) =
  G.eq-sigma (reflect-family r h {A} {A′} p) (reflect-family (L.liftR r) (lift-injective r h) {B} {B′} q)
