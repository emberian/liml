{-# OPTIONS --cubical --safe --guardedness #-}
module ModalCubes where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
import TwoPort as Port

private
  variable
    ℓΓ ℓΔ ℓK ℓL ℓA : Level
    Γ : Type ℓΓ
    Δ : Type ℓΔ

-- A mode is a capability family. Crossing its lock supplies an actual
-- capability at the present context. It can vary with the context.
Locked : (Γ : Type ℓΓ) → (Γ → Type ℓK) → Type (ℓ-max ℓΓ ℓK)
Locked Γ K = Σ Γ K

Box : (K : Γ → Type ℓK) → (Locked Γ K → Type ℓA) → Γ → Type (ℓ-max ℓK ℓA)
Box K A γ = (k : K γ) → A (γ , k)

liftEnv : (σ : Δ → Γ) (K : Γ → Type ℓK) → Locked Δ (λ δ → K (σ δ)) → Locked Γ K
liftEnv σ K (δ , k) = σ δ , k

seal : {K : Γ → Type ℓK} {A : Locked Γ K → Type ℓA}
     → ((u : Locked Γ K) → A u) → ((γ : Γ) → Box K A γ)
seal body γ k = body (γ , k)

openAt : {K : Γ → Type ℓK} {A : Locked Γ K → Type ℓA}
       → ((γ : Γ) → Box K A γ) → ((u : Locked Γ K) → A u)
openAt code (γ , k) = code γ k

seal-β : {K : Γ → Type ℓK} {A : Locked Γ K → Type ℓA}
         (body : (u : Locked Γ K) → A u)
       → openAt {A = A} (seal body) ≡ body
seal-β body = refl

seal-η : {K : Γ → Type ℓK} {A : Locked Γ K → Type ℓA}
         (code : (γ : Γ) → Box K A γ)
       → seal {A = A} (openAt code) ≡ code
seal-η code = refl

-- Beck--Chevalley for this dependent right adjoint. Substitution changes
-- both the world and the type of admissible capabilities.
box-base-change : (σ : Δ → Γ) (K : Γ → Type ℓK) (A : Locked Γ K → Type ℓA) (δ : Δ)
                → Box K A (σ δ) ≡ Box (λ d → K (σ d)) (λ u → A (liftEnv σ K u)) δ
box-base-change σ K A δ = refl

-- Adjacent locks can be crossed by one dependent pair of capabilities.
-- The second may depend on precisely which first capability was supplied.
open-twice : (K : Γ → Type ℓK) (L : Locked Γ K → Type ℓL)
             (A : Locked (Locked Γ K) L → Type ℓA) (γ : Γ)
           → Box K (Box L A) γ → ((kl : Σ[ k ∈ K γ ] L (γ , k)) → A ((γ , fst kl) , snd kl))
open-twice K L A γ r (k , l) = r k l

seal-twice : (K : Γ → Type ℓK) (L : Locked Γ K → Type ℓL)
             (A : Locked (Locked Γ K) L → Type ℓA) (γ : Γ)
           → ((kl : Σ[ k ∈ K γ ] L (γ , k)) → A ((γ , fst kl) , snd kl)) → Box K (Box L A) γ
seal-twice K L A γ b k l = b (k , l)

locks-β : (K : Γ → Type ℓK) (L : Locked Γ K → Type ℓL)
          (A : Locked (Locked Γ K) L → Type ℓA) (γ : Γ)
          (r : (kl : Σ[ k ∈ K γ ] L (γ , k)) → A ((γ , fst kl) , snd kl))
        → open-twice K L A γ (seal-twice K L A γ r) ≡ r
locks-β K L A γ r = refl

locks-η : (K : Γ → Type ℓK) (L : Locked Γ K → Type ℓL)
          (A : Locked (Locked Γ K) L → Type ℓA) (γ : Γ) (r : Box K (Box L A) γ)
        → seal-twice K L A γ (open-twice K L A γ r) ≡ r
locks-η K L A γ r = refl

-- An open box in a locked family. Both the environment and the type of
-- capability may change along the filling direction. The tube is available
-- on φ; the saved cap must agree with that tube at the starting face.
module OpenBox {Γ : Type ℓΓ} (K : Γ → Type ℓK) (A : Locked Γ K → Type ℓA)
               (world : I → Γ) (φ : I)
               (tube : (i : I) → Partial φ (Box K A (world i)))
               (cap : Box K A (world i0) [ φ ↦ tube i0 ]) where

  lockedFill : (i : I) → Box K A (world i)
  lockedFill = fill (λ i → Box K A (world i)) tube cap

  cap-β : lockedFill i0 ≡ outS cap
  cap-β = refl

  side-β : (i : I) → PartialP φ (λ on → lockedFill i ≡ tube i on)
  side-β i = λ { (φ = i1) → refl }

  -- There are two ways to fill under a moving capability: apply the
  -- filled code at that capability, or open all its premises first.
  module Along (key : (i : I) → K (world i)) where
    openedFill : (i : I) → A (world i , key i)
    openedFill = fill (λ i → A (world i , key i))
                    (λ i on → tube i on (key i)) (inS (outS cap (key i0)))

    -- This is a path between the two fillers at every depth, relative to
    -- the original cap and the entire specified tube. No truncation of A.
    open-fill-square : (i : I) → lockedFill i (key i) ≡ openedFill i
    open-fill-square i j =
      fill (λ t → A (world t , key t))
           (λ t → λ { (j = i0) → lockedFill t (key t)
                    ; (j = i1) → openedFill t
                    ; (φ = i1) → tube t 1=1 (key t) })
           (inS (outS cap (key i0))) i

    square-cap : open-fill-square i0 ≡ refl
    square-cap = refl

    square-side : (i j : I) → PartialP φ (λ on → open-fill-square i j ≡ tube i on (key i))
    square-side i j = λ { (φ = i1) → refl }

-- The same chosen filler is stable under arbitrary context substitution,
-- including the square comparing opening and filling.
module Reindex {Γ : Type ℓΓ} {Δ : Type ℓΔ} (σ : Δ → Γ)
               (K : Γ → Type ℓK) (A : Locked Γ K → Type ℓA)
               (d : I → Δ) (φ : I)
               (tube : (i : I) → Partial φ (Box K A (σ (d i))))
               (cap : Box K A (σ (d i0)) [ φ ↦ tube i0 ])
               (key : (i : I) → K (σ (d i))) where
  module Here = OpenBox (λ δ → K (σ δ)) (λ x → A (liftEnv σ K x)) d φ tube cap
  module There = OpenBox K A (λ i → σ (d i)) φ tube cap

  fill-substitution : (i : I) → Here.lockedFill i ≡ There.lockedFill i
  fill-substitution i = refl

  square-substitution : (i : I) → Here.Along.open-fill-square key i ≡ There.Along.open-fill-square key i
  square-substitution i = refl

-- A contextual example. A fresh interface supplies an anonymous two-port
-- board. Gaining a marked port is a mode lock; it permits code to *name*
-- and fill that port. Without the mark there is no coherent default.
mark : (P : Port.TwoPort) → Box Port.Address (λ u → Port.Owned (fst u)) P
mark = Port.initial-move

no-unlocked-selection : ((P : Port.TwoPort) → Port.Address P) → ⊥
no-unlocked-selection = Port.no-default

mark-transport : {P Q : Port.TwoPort} (p : P ≡ Q) (k : Port.Address P)
               → subst Port.Owned p (mark P k) ≡ mark Q (subst Port.Address p k)
mark-transport p k = fromPathP (λ i → mark (p i) (subst-filler Port.Address p k i))

mark-swap : (k : Bool) → subst Port.Owned Port.swap (mark Port.standard k) ≡ mark Port.standard (not k)
mark-swap k = mark-transport Port.swap k ∙ cong (mark Port.standard) (Port.rename k)

-- The projection computes across the univalent loop, and a path carries
-- the open-slot witness together with its board rather than casting an ID.
marked-port-β : (subst Port.Owned Port.swap (mark Port.standard false)) .snd .fst ≡ true
marked-port-β = cong (λ o → o .snd .fst) (mark-swap false)

fill-marked-square : {P Q : Port.TwoPort} (p : P ≡ Q) (k : Port.Address P)
                   → subst Port.Board p (Port.fill P (mark P k))
                   ≡ Port.fill Q (mark Q (subst Port.Address p k))
fill-marked-square {P} {Q} p k = Port.fill-natural p (mark P k) ∙ cong (Port.fill Q) (mark-transport p k)

-- An external dimension may alter the boundary formula itself. The
-- filling direction is i; substitutions for the transverse coordinate j
-- include either face, reversal, degeneracy and cubical connections.
module Dimensional {Γ : Type ℓΓ} (K : Γ → Type ℓK) (A : Locked Γ K → Type ℓA)
                   (world : I → I → Γ) (φ : I → I)
                   (tube : (j i : I) → Partial (φ j) (Box K A (world j i)))
                   (cap : (j : I) → Box K A (world j i0) [ φ j ↦ tube j i0 ])
                   (key : (j i : I) → K (world j i)) where
  cube : (j i : I) → Box K A (world j i)
  cube j = OpenBox.lockedFill K A (world j) (φ j) (tube j) (cap j)

  cube-square : (j i : I) → cube j i (key j i)
              ≡ OpenBox.Along.openedFill K A (world j) (φ j) (tube j) (cap j) (key j) i
  cube-square j = OpenBox.Along.open-fill-square K A (world j) (φ j) (tube j) (cap j) (key j)

module DimensionChange {Γ : Type ℓΓ} (K : Γ → Type ℓK) (A : Locked Γ K → Type ℓA)
                       (world : I → I → Γ) (φ : I → I)
                       (tube : (j i : I) → Partial (φ j) (Box K A (world j i)))
                       (cap : (j : I) → Box K A (world j i0) [ φ j ↦ tube j i0 ])
                       (key : (j i : I) → K (world j i)) (θ : I → I) where
  module Original = Dimensional K A world φ tube cap key
  module Reindexed = Dimensional K A (λ j → world (θ j)) (λ j → φ (θ j))
                             (λ j → tube (θ j)) (λ j → cap (θ j)) (λ j → key (θ j))

  fill-dimension : (j i : I) → Reindexed.cube j i ≡ Original.cube (θ j) i
  fill-dimension j i = refl

  square-dimension : (j i : I) → Reindexed.cube-square j i ≡ Original.cube-square (θ j) i
  square-dimension j i = refl
