{-# OPTIONS --cubical --safe --guardedness #-}
module NativeReplyRepresentation where

open import Cubical.Foundations.Prelude renaming (J to path-induction)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Function using (2-Constant; 3-Constant)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Maybe.Base using (just)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd; Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.HITs.PropositionalTruncation as Tr using (∥_∥₁; ∣_∣₁)
open import ReplyUniverse
import ReplyUniverseTyping as T
import ReplyUniverseProtocol as Numeric
import ReplyUniverseGrowth as G

-- A family of actual source interpreters over an arbitrary space of
-- environments. Each instantiates the same opcode-32 program. Its proof
-- type at every concrete database triple may vary continuously with t.
module Family {c e} (K : Type c) (J : K → ℕ → ℕ → ℕ → Type e) where
  module At (t : K) = G.At (J t)
  module M (t : K) = Numeric.Model (J t)
  module Run {Γ p} (d : T.Formed Γ p) (vs : Words)
      (env : ∀ t → M.C.Env t Γ (registers vs)) where
    machine : (t : K) → M.P.Program t (λ _ → M.Result t) vs
    machine t = M.run t d vs (env t)
    History = Σ[ t ∈ K ] M.P.Play t (machine t)
    packet : History → Words
    packet (t , ρ) = M.fields t (machine t) ρ

    -- The discrete return announces the same address and word in the
    -- actual source algebra. It depends on the packet and the fixed source.
    result : (r : History) → Numeric.finish p vs (packet r) ≡
      just (M.erase (fst r) (M.P.value (fst r) (machine (fst r)) (snd r)))
    result (t , ρ) = M.readback t d vs (env t) ρ

    Reasons : Words → Type _
    Reasons xs = Σ[ t ∈ K ] At.Can t (G.manifest p vs xs)

    layout : History ≃ Σ Words Reasons
    layout = Σ-cong-equiv-snd (λ t → At.receipts t d vs (env t))
      ∙ₑ isoToEquiv (iso (λ { (t , xs , proof) → xs , t , proof })
        (λ { (xs , t , proof) → t , xs , proof }) (λ _ → refl) (λ _ → refl))

    -- Compute the genuine homotopy fiber of serialization, including the
    -- identification with the fixed chronological native payload.
    origins : (xs : Words) → fiber packet xs ≃ Reasons xs
    origins xs = Σ-cong-equiv-fst {B = λ z → fst z ≡ xs} layout
      ∙ₑ invEquiv (fiberProjEquiv Words Reasons xs)

    -- A client gets a packet and mere receipt admission. What remains
    -- necessary *for that packet* to implement a specified continuation?
    -- A set-valued client needs pairwise agreement across all origins. A
    -- groupoid-valued client also needs the compatible triangles.
    module On {j} (xs : Words) (V : Type j) where
      Actual = fiber packet xs
      Bare = ∥ Actual ∥₁
      restrict : (Bare → V) → Actual → V
      restrict reader o = reader ∣ o ∣₁

      set-client : isSet V → (saved : Actual → V) → fiber restrict saved ≃ 2-Constant saved
      set-client h saved = Σ-cong-equiv-fst {B = λ g → fst g ≡ saved} (Tr.trunc→Set≃ h)
        ∙ₑ invEquiv (fiberProjEquiv _ 2-Constant saved)

      groupoid-client : isGroupoid V → (saved : Actual → V) → fiber restrict saved ≃ 3-Constant saved
      groupoid-client h saved = Σ-cong-equiv-fst {B = λ g → fst g ≡ saved} (Tr.trunc→Gpd≃ h)
        ∙ₑ invEquiv (fiberProjEquiv _ 3-Constant saved)

-- Decorate a database entry with a path from a common clock origin. Each
-- consulted occurrence receives its *own* witness at the same cut. For a
-- nonempty manifest, one witness fixes the origin and the remaining ones
-- become relative loops. Admission evidence is retained independently.
module Clocked {ℓ} (X : Type ℓ) (base : X) (Admit : ℕ → ℕ → ℕ → Type ℓ) where
  J : X → ℕ → ℕ → ℕ → Type ℓ
  J t r k v = Admit r k v × (base ≡ t)

  module Algebras = Family X J
  module Rows = G.At Admit

  Clocks : List Fact → X → Type ℓ
  Clocks [] t = Unit*
  Clocks (_ ∷ fs) t = (base ≡ t) × Clocks fs t

  separate : ∀ t fs → Algebras.At.All t fs ≃ (Rows.All fs × Clocks fs t)
  separate t [] = isoToEquiv (iso (λ _ → tt* , tt*) (λ _ → tt*) (λ _ → refl) (λ _ → refl))
  separate t (f ∷ fs) =
    Σ-cong-equiv-snd (λ _ → separate t fs) ∙ₑ
      isoToEquiv (iso (λ { ((u , p) , us , ps) → (u , us) , p , ps })
        (λ { ((u , us) , p , ps) → (u , p) , us , ps }) (λ _ → refl) (λ _ → refl))

  clock-origins : ∀ fs → (Σ[ t ∈ X ] Algebras.At.All t fs) ≃
    (Rows.All fs × (Σ[ t ∈ X ] Clocks fs t))
  clock-origins fs = Σ-cong-equiv-snd (λ t → separate t fs) ∙ₑ
    isoToEquiv (iso (λ { (t , u , ps) → u , t , ps })
      (λ { (u , t , ps) → t , u , ps }) (λ _ → refl) (λ _ → refl))

  choose-origin : ∀ f fs → (Σ[ t ∈ X ] Clocks (f ∷ fs) t) ≃ Clocks fs base
  choose-origin f fs = isoToEquiv (iso collect store-clock right left)
    where
    collect : (Σ[ t ∈ X ] Clocks (f ∷ fs) t) → Clocks fs base
    collect (t , p , ps) = subst (Clocks fs) (sym p) ps
    store-clock : Clocks fs base → Σ[ t ∈ X ] Clocks (f ∷ fs) t
    store-clock ps = base , refl , ps
    right : ∀ ps → collect (store-clock ps) ≡ ps
    right ps = substRefl {B = Clocks fs} ps
    left : ∀ z → store-clock (collect z) ≡ z
    left (t , p , ps) = path-induction
      (λ t p → (ps : Clocks fs t) → store-clock (collect (t , p , ps)) ≡ (t , p , ps))
      (λ ps → cong store-clock (right ps)) p ps

  -- No inhabitedness, truncation, or uniqueness assumption on the
  -- witnessing database. This also computes empty admitted fibers.
  nonempty : ∀ f fs → (Σ[ t ∈ X ] Algebras.At.All t (f ∷ fs)) ≃
    (Rows.All (f ∷ fs) × Clocks fs base)
  nonempty f fs = clock-origins (f ∷ fs) ∙ₑ Σ-cong-equiv-snd (λ _ → choose-origin f fs)

  module Source {Γ p} (d : T.Formed Γ p) vs env where
    module R = Algebras.Run {Γ = Γ} {p = p} d vs env

    -- Derived on the actual typed execution of ANY source with this
    -- selected manifest. The number of loop coordinates is length fs.
    relative : ∀ xs f fs → G.manifest p vs xs ≡ just (f ∷ fs) →
      fiber R.packet xs ≃ (Rows.All (f ∷ fs) × Clocks fs base)
    relative xs f fs h = R.origins xs ∙ₑ
      subst (λ m → R.Reasons xs ≃ (Σ[ t ∈ X ] Algebras.At.Can t m))
        h (Cubical.Foundations.Equiv.idEquiv _) ∙ₑ nonempty f fs

    uninspected : ∀ xs → G.manifest p vs xs ≡ just [] → fiber R.packet xs ≃ X
    uninspected xs h = R.origins xs ∙ₑ
      subst (λ m → R.Reasons xs ≃ (Σ[ t ∈ X ] Algebras.At.Can t m))
        h (Cubical.Foundations.Equiv.idEquiv _) ∙ₑ
      isoToEquiv (iso fst (λ t → t , tt*) (λ _ → refl) (λ _ → refl))
