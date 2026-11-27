{-# OPTIONS --safe --cubical --guardedness #-}
module ExchangeCube where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (false; true)
open import Cubical.HITs.Interval.Base using (Interval; zero; one; seg; isContrInterval)
import TwoPort as Ports
open import ResidentProtocol using (Signature; module Protocol)

-- A caller supplies one labeling H of the entire parameter cube. Giving just
-- three loops, or even six unrelated commuting faces, does not supply H.
ParameterCube : Type₀
ParameterCube = Interval × Interval × Interval

vertex : Interval → Interval → Interval → ParameterCube
vertex x y z = x , y , z

start end : ParameterCube
start = zero , zero , zero
end   = one , one , one

X : (y z : Interval) → vertex zero y z ≡ vertex one y z
X y z i = seg i , y , z

Y : (x z : Interval) → vertex x zero z ≡ vertex x one z
Y x z i = x , seg i , z

Z : (x y : Interval) → vertex x y zero ≡ vertex x y one
Z x y i = x , y , seg i

XY : (z : Interval) → X zero z ∙ Y one z ≡ Y zero z ∙ X one z
XY z = Square→compPath (λ i j → seg i , seg j , z)

XZ : (y : Interval) → X y zero ∙ Z one y ≡ Z zero y ∙ X y one
XZ y = Square→compPath (λ i j → seg i , y , seg j)

YZ : (x : Interval) → Y x zero ∙ Z x one ≡ Z x zero ∙ Y x one
YZ x = Square→compPath (λ i j → x , seg i , seg j)

xyz yxz yzx zyx xzy zxy : start ≡ end
xyz = X zero zero ∙ Y one zero ∙ Z one one
yxz = Y zero zero ∙ X one zero ∙ Z one one
yzx = Y zero zero ∙ Z zero one ∙ X one one
zyx = Z zero zero ∙ Y zero one ∙ X one one
xzy = X zero zero ∙ Z one zero ∙ Y one one
zxy = Z zero zero ∙ X zero one ∙ Y one one

-- Prefix exchange under a common suffix. Associators appear because the
-- evaluation order of our three-edge paths is right-associated.
swapPrefix : ∀ {ℓ} {A : Type ℓ} {a b c d e : A}
           (p : a ≡ b) (q : b ≡ d) (r : a ≡ c) (s : c ≡ d)
           (t : d ≡ e) → p ∙ q ≡ r ∙ s → p ∙ q ∙ t ≡ r ∙ s ∙ t
swapPrefix p q r s t face =
  assoc p q t ∙ cong (_∙ t) face ∙ sym (assoc r s t)

xyz-yxz : xyz ≡ yxz
xyz-yxz = swapPrefix (X zero zero) (Y one zero) (Y zero zero) (X one zero) (Z one one) (XY zero)

yxz-yzx : yxz ≡ yzx
yxz-yzx = cong (Y zero zero ∙_) (XZ one)

yzx-zyx : yzx ≡ zyx
yzx-zyx = swapPrefix (Y zero zero) (Z zero one) (Z zero zero) (Y zero one) (X one one) (YZ zero)

xyz-xzy : xyz ≡ xzy
xyz-xzy = cong (X zero zero ∙_) (YZ one)

xzy-zxy : xzy ≡ zxy
xzy-zxy = swapPrefix (X zero zero) (Z one zero) (Z zero zero) (X zero one) (Y one one) (XZ zero)

zxy-zyx : zxy ≡ zyx
zxy-zyx = cong (Z zero zero ∙_) (XY one)

braid₁₂₁ braid₂₁₂ : xyz ≡ zyx
braid₁₂₁ = xyz-yxz ∙ yxz-yzx ∙ yzx-zyx
braid₂₁₂ = xyz-xzy ∙ xzy-zxy ∙ zxy-zyx

-- Only the parameter space is contractible. The world and the receipts
-- below may have nontrivial paths, including higher paths.
cube-contracts : isContr ParameterCube
cube-contracts = start , λ { (x , y , z) i →
  isContrInterval .snd x i , isContrInterval .snd y i , isContrInterval .snd z i }

cube-set : isSet ParameterCube
cube-set = isProp→isSet (isContr→isProp cube-contracts)

exchange-cube : braid₁₂₁ ≡ braid₂₁₂
exchange-cube = isProp→isSet (cube-set start end) xyz zyx braid₁₂₁ braid₂₁₂

module Action {ℓ ℓ' : Level} {World : Type ℓ}
              (H : ParameterCube → World) (Receipt : World → Type ℓ') where

  carry : start ≡ end → Receipt (H start) → Receipt (H end)
  carry p = subst Receipt (cong H p)

  -- Two equalities of *functions* between different receipt types. Each is
  -- induced by its own sequence of adjacent exchanges in the labeled cube.
  along₁₂₁ along₂₁₂ : carry xyz ≡ carry zyx
  along₁₂₁ = cong carry braid₁₂₁
  along₂₁₂ = cong carry braid₂₁₂

  exchanges-cohere : along₁₂₁ ≡ along₂₁₂
  exchanges-cohere k j = carry (exchange-cube k j)

  resume-agrees : ∀ {f} (u : Receipt (H start)) (Future : Receipt (H end) → Type f)
    (k : Future (carry xyz u)) →
    subst Future (λ j → along₁₂₁ j u) k ≡ subst Future (λ j → along₂₁₂ j u) k
  resume-agrees u Future k i = subst Future (λ j → exchanges-cohere i j u) k

-- Instantiate the higher cell on the calculus's syntax together with one
-- of its actual plays. The continuation runs at the world reached by that
-- play and its result type may depend on the whole program/receipt pair.
module MachineCube {w c r a b : Level} (S : Signature w c r)
                   (H : ParameterCube → Signature.World S)
                   (A : Signature.World S → Type a) where
  module P = Protocol S
  Execution : P.World → Type (ℓ-max w (ℓ-max c (ℓ-max r a)))
  Execution x = Σ[ t ∈ P.Program A x ] P.Play t

  module E = Action H Execution
  Future : (B : Execution (H end) → P.World → Type b)
         → Execution (H end) → Type (ℓ-max w (ℓ-max c (ℓ-max r b)))
  Future B e = P.Program (B e) (P.end (e .fst) (e .snd))

  program-exchange : (u : Execution (H start)) (B : Execution (H end) → P.World → Type b)
                     (k : Future B (E.carry xyz u)) →
    subst (Future B) (λ j → E.along₁₂₁ j u) k ≡ subst (Future B) (λ j → E.along₂₁₂ j u) k
  program-exchange u B = E.resume-agrees u (Future B)

-- A concrete nonconstant family. All eight vertices have the standard
-- presentation. Each edge presents one of three anonymous ports differently.
portLine : Interval → Ports.TwoPort
portLine zero = Ports.standard
portLine one  = Ports.standard
portLine (seg i) = Ports.swap i

Systems : Type₁
Systems = Ports.TwoPort × Ports.TwoPort × Ports.TwoPort

parallel-renames : ParameterCube → Systems
parallel-renames (x , y , z) = portLine x , portLine y , portLine z

Receipt₃ : Systems → Type₀
Receipt₃ (a , b , c) = Ports.Address a × Ports.Address b × Ports.Address c

module Renames = Action parallel-renames Receipt₃
diagonal : start ≡ end
diagonal i = seg i , seg i , seg i

three-renames-compute : Renames.carry xyz (false , true , false) ≡ (true , false , true)
three-renames-compute = cong (λ p → Renames.carry p (false , true , false))
                             (cube-set start end xyz diagonal) ∙ diagonal-β
  where
  diagonal-β : Renames.carry diagonal (false , true , false) ≡ (true , false , true)
  diagonal-β = refl

-- A concrete obstruction to handing out independence on endpoint equality:
-- exchanging two ports and flipping the first one both return to the very
-- same interface. When both operations touch the first port their orders
-- leave different receipts, so no square can justify this exchange.
module Overlap where
  open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
  open import Cubical.Foundations.Univalence using (ua; uaβ)
  open import Cubical.Foundations.Equiv.Base using (_≃_)
  open import Cubical.Foundations.Transport using (transportComposite)
  open import Cubical.Data.Bool using (Bool; not; notnot; true≢false)
  open import Cubical.Data.Empty using (⊥)

  Slots = Bool × Bool
  exchange flipFirst : Slots → Slots
  exchange (a , b) = b , a
  flipFirst (a , b) = not a , b

  flipTwice : (x : Slots) → flipFirst (flipFirst x) ≡ x
  flipTwice (a , b) i = notnot a i , b

  swapE flipE : Slots ≃ Slots
  swapE = isoToEquiv (iso exchange exchange (λ _ → refl) (λ _ → refl))
  flipE = isoToEquiv (iso flipFirst flipFirst flipTwice flipTwice)

  S F : Slots ≡ Slots
  S = ua swapE
  F = ua flipE

  seed : Slots
  seed = false , false

  swapFlip : transport (S ∙ F) seed ≡ (true , false)
  swapFlip = transportComposite S F seed ∙
             cong (transport F) (uaβ swapE seed) ∙ uaβ flipE (exchange seed)

  flipSwap : transport (F ∙ S) seed ≡ (false , true)
  flipSwap = transportComposite F S seed ∙
             cong (transport S) (uaβ flipE seed) ∙ uaβ swapE (flipFirst seed)

  no-exchange : (S ∙ F ≡ F ∙ S) → ⊥
  no-exchange h = true≢false (cong fst
    (sym swapFlip ∙ cong (λ p → transport p seed) h ∙ flipSwap))
