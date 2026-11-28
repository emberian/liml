{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCaptureItinerary where

open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEq; retEq; invEquiv; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeEmbedding

-- A presentation of the actual path space, including all of its paths.
-- Reopening a presentation supplies a path of concrete source worlds.
record Itinerary {ℓ} (Motion : Type ℓ) : Type (ℓ-suc ℓ) where
  constructor listed
  field
    Payments : Type ℓ
    inspect : Motion ≃ Payments
  replay : Payments → Motion
  replay = invEq inspect

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module B = GenerativeEmbedding.Model Key Ticket Answers using (worlds; El; family; module I; module D)
  private module I = B.I using (World; env)
  private module D = B.D using (Val)

  module Next {Γ a} (s : G.Tel Γ) (A : G.Ty Γ a)
    (w : I.World (B.worlds s)) (x : D.Val a) (h : B.El A (I.env (B.worlds s) w) x)
    (e : I.World (B.worlds s)) (y : D.Val a) (k : B.El A (I.env (B.worlds s) e) y)
    (past : Itinerary (w ≡ e)) where
    private
      module Old = Itinerary past
      fee = B.family (B.worlds s) A
      due : w ≡ e → Type ℓ
      due q = Σ[ t ∈ x ≡ y ] PathP (λ i → fee (q i) (t i)) h k

    -- Fix both the paid itinerary of the old context and the native
    -- path of the next value. A reply to the resulting hole is a path
    -- of that declaration's warrant along *both* chosen motions.
    Choices = Old.Payments × (x ≡ y)
    Reply : Choices → Type ℓ
    Reply (q , t) = PathP (λ i → fee (Old.replay q i) (t i)) h k

    Motion = Path (I.World (B.worlds (G.snoc s A))) (w , x , h) (e , y , k)

    private
      unpack : Motion ≃ Σ (w ≡ e) due
      unpack = isoToEquiv (iso
        (λ p → cong fst p , (λ i → fst (snd (p i))) , (λ i → snd (snd (p i))))
        (λ { (q , t , r) i → q i , t i , r i }) (λ _ → refl) (λ _ → refl))

    classify : Motion ≃ Σ Choices Reply
    classify = unpack
      ∙ₑ Σ-cong-equiv-snd (λ q → pathToEquiv (cong due (sym (retEq Old.inspect q))))
      ∙ₑ Σ-cong-equiv-fst {B = λ q → due (Old.replay q)} Old.inspect
      ∙ₑ isoToEquiv (iso (λ { (q , t , r) → (q , t) , r }) (λ { ((q , t) , r) → q , t , r })
        (λ _ → refl) (λ _ → refl))

    stop : Motion → Choices
    stop p = fst (fst classify p)
    remaining : (at : Choices) → fiber stop at ≃ Reply at
    remaining at = Σ-cong-equiv-fst {B = λ z → fst z ≡ at} classify
      ∙ₑ invEquiv (fiberProjEquiv Choices Reply at)

    fill : (at : Choices) → Reply at → fiber stop at
    fill at = invEq (remaining at)

  -- Recursion follows the retained declarations in their creation order.
  -- The changing key of a reply may use all preceding values and grants.
  describe : ∀ {Γ} (s : G.Tel Γ) (w e : I.World (B.worlds s)) → Itinerary (w ≡ e)
  describe G.root w e = listed (Unit* {ℓ}) (isoToEquiv (iso (λ _ → tt*) (λ _ → refl) (λ _ → refl) (λ _ → refl)))
  describe (G.snoc s A) (w , x , h) (e , y , k) = listed _ (Next.classify s A w x h e y k (describe s w e))
