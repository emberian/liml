{-# OPTIONS --cubical --safe --guardedness #-}
module PureLambdaDerivationCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetRetract; isSet×; isSet→SquareP)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaCompare as F
import PureLambdaDenotation
import PureLambdaDisplayedSound as DS
import PureLambdaSoundness as N
import PureLambdaEquations as E

-- Data can be reified in a fixed world without introducing a fresh variable.
data Data : L.Ty → Type where
  keyᴰ : Data L.key
  ticketᴰ : Data L.ticket
  pairᴰ : ∀ {a b} → Data a → Data b → Data (a L.⊗ b)

-- A first-order variable can accept any finite list of data arguments and
-- produce two further callable variables by returning a product.
data FirstOrder : L.Ty → Type where
  key¹ : FirstOrder L.key
  ticket¹ : FirstOrder L.ticket
  pair¹ : ∀ {a b} → FirstOrder a → FirstOrder b → FirstOrder (a L.⊗ b)
  fun¹ : ∀ {a b} → Data a → FirstOrder b → FirstOrder (a L.⇒ b)

FirstContext : L.Ctx → Type
FirstContext Γ = ∀ {a} → L.Var Γ a → FirstOrder a

module Model {ℓ} (K T : Type ℓ) where
  module D = PureLambdaDenotation.Model K T

  module Chart {Ξ} (δ : D.Env Ξ) where
    Repr : (a : L.Ty) → D.Val a → Type ℓ
    Repr a x = Σ[ n ∈ L.Nf Ξ a ] D.eval (L.embed n) δ ≡ x

    module G = DS.Model K T (Repr L.key) (Repr L.ticket)

    reify : ∀ {a} → Data a → {x : D.Val a} → G.P a x → Repr a x
    reify keyᴰ x = lower x
    reify ticketᴰ x = lower x
    reify (pairᴰ a b) x =
      L.pairN (fst l) (fst r) , (λ i → snd l i , snd r i)
      where
      l = reify a (fst x)
      r = reify b (snd x)

    reflect : ∀ {a} → FirstOrder a → (n : L.Ne Ξ a) → G.P a (D.eval (L.embedNe n) δ)
    reflect key¹ n = lift (L.atomK n , refl)
    reflect ticket¹ n = lift (L.atomT n , refl)
    reflect (pair¹ a b) n = reflect a (L.firstN n) , reflect b (L.secondN n)
    reflect (fun¹ {b = b} a f) n x h = subst (G.P b) (cong (D.eval (L.embedNe n) δ) (snd q))
                                              (reflect f (n L.· fst q))
      where q = reify a h

    context : FirstContext Ξ → G.Env⁺ δ
    context fo v = reflect (fo v) (L.head v)

    -- The *graph* of evaluation is discrete even over a higher carrier.
    -- Its path to the actual semantic point is part of the witness.
    graph-set : ∀ {a} → isSet (Σ[ x ∈ D.Val a ] Lift {j = ℓ} (Repr a x))
    graph-set {a} = isSetRetract (λ z → fst (lower (snd z)))
      (λ n → D.eval (L.embed n) δ , lift (n , refl))
      (λ { (x , lift (n , p)) i → p i , lift (n , (λ j → p (i ∧ j))) }) F.nfSet

    total-set : ∀ {a} → Data a → isSet (Σ[ x ∈ D.Val a ] G.P a x)
    total-set keyᴰ = graph-set {L.key}
    total-set ticketᴰ = graph-set {L.ticket}
    total-set (pairᴰ a b) =
      isSetRetract (λ { ((x , y) , (h , k)) → (x , h) , (y , k) })
        (λ { ((x , h) , (y , k)) → (x , y) , (h , k) }) (λ _ → refl)
        (isSet× (total-set a) (total-set b))

    lift-sound : ∀ {Γ a} {t u : L.Term Γ a} (e : t L.≈ u) {γ : D.Env Γ} (η : G.Env⁺ γ) →
        Path (Σ[ x ∈ D.Val a ] G.P a x) (D.eval t γ , G.eval⁺ t η) (D.eval u γ , G.eval⁺ u η)
    lift-sound e {γ} η i = D.sound e γ i , G.sound⁺ e η i

    coherent : ∀ {Γ a} {t u : L.Term Γ a} (g : Data a) (e d : t L.≈ u) {γ : D.Env Γ}
      (η : G.Env⁺ γ) → D.sound e γ ≡ D.sound d γ
    coherent g e d η = cong (cong fst) (total-set g _ _ (lift-sound e η) (lift-sound d η))

    normalization-square : ∀ {Γ a} {t u : L.Term Γ a} (g : Data a) (e : t L.≈ u) {γ : D.Env Γ}
      (η : G.Env⁺ γ) →
      Square (D.sound e γ) (cong (λ n → D.eval (L.embed n) γ) (E.nf-invariant e))
        (D.normalization t γ) (D.normalization u γ)
    normalization-square {t = t} {u} g e {γ} η i j = fst (square i j)
      where
      tt = lift-sound (N.normalizes t) η
      uu = lift-sound (N.normalizes u) η
      top : _
      top i = D.eval (L.embed (E.nf-invariant e i)) γ , G.eval⁺ (L.embed (E.nf-invariant e i)) η
      square = isSet→SquareP (λ _ _ → total-set g) (lift-sound e η) top tt uu

  all-derivations : ∀ {Γ a} {t u : L.Term Γ a} → FirstContext Γ → Data a →
    (e d : t L.≈ u) (γ : D.Env Γ) → D.sound e γ ≡ D.sound d γ
  all-derivations ctx g e d γ = C.coherent g e d (C.context ctx)
    where module C = Chart γ
