{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedQuoteService where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedJudgments
import ReflectedContextualQuote
import ReflectedQuoteFiber

-- A resident of the existing judgment service asks first for a lower
-- inhabitant and then for a judgment selected from that exact inhabitant.
module For {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module T = ReflectedJudgments.Tower Atom Edge
  module S = T.L
  module M = T.M
  module Q = ReflectedContextualQuote.For Atom Edge

  first-question : T.Authorized → T.Judgment
  first-question g = snd (fst g)

  Frame = Σ[ g ∈ T.Authorized ] (T.Read (first-question g) → T.Judgment)
  live : M.Con Frame
  live = M.extend (M.extend (M.extend M.empty M.name) (M.evidence M.top))
                  (M.piT (M.evidence (M.inst M.top M.wk)) M.name)

  begin : M.Tm Frame (λ _ → T.Judgment) (λ frame → first-question (fst frame))
  begin = M.inst (M.inst M.top M.wk) M.wk

  after-first : M.Tm (Σ[ g ∈ Frame ] T.Read (first-question (fst g))) (λ _ → T.Judgment)
                       (λ { (g , t) → snd g t })
  after-first = M.app (M.inst M.top M.wk) M.top

  body : M.Body live (λ g → first-question (fst g)) T.Read
  body = M.demand begin (M.inst M.top M.wk) (M.inst begin M.wk)
           (M.demand after-first M.top (M.inst after-first M.wk) (M.finish M.top))

  -- The callback installed in the frame constructs the comparison
  -- statement only. The second peer must supply its inhabitant.
  module Find {Γ : S.Con} {a : S.Ty Γ} (z : Q.Code a) where
    statement : S.Tm Γ a → T.Judgment
    statement t = T.conversion (T.terms Γ (S.codeT Γ a)) (Q.emit t) z

    frame : Frame
    frame = ((tt* , T.terms Γ a) , Q.reopen z) , statement

    present : M.Run body frame ≃ fiber (Q.emit {Γ} {a}) z
    present = isoToEquiv (iso (λ { (t , p , _) → t , p })
      (λ { (t , p) → t , p , tt* }) (λ _ → refl) (λ { (t , p , tt*) → refl }))

    -- This equivalence counts all complete interactions, including paths
    -- between the supplied proofs. Looking only for a re-quotation path
    -- without its coherence would classify a different receipt space.
    complete : M.P.Play (M.denote body frame) ≃
      (Σ[ p ∈ Q.requote z ≡ z ] cong Q.reopen p ≡ Q.reopen-emit (Q.reopen z))
    complete = invEquiv (M.run-adequacy body frame) ∙ₑ present
               ∙ₑ ReflectedQuoteFiber.For.quotation-fiber Atom Edge z

    at-statement : (t : S.Tm Γ a) (p : Q.emit t ≡ z) →
      M.stop body frame (t , p , tt*) ≡ statement t
    at-statement t p = refl

    returned : (t : S.Tm Γ a) (p : Q.emit t ≡ z) →
      M.result body frame (t , p , tt*) ≡ p
    returned t p = refl

  -- A context edit gives a canonical answer to both questions, even when
  -- no presentation of the original code was supplied. If a peer did
  -- present its own body, its original choice and equality can be carried.
  after-rebase : ∀ {Γ Δ a} (z : Q.Code {Γ} a) (σ : S.Sub Δ Γ) →
                 M.Run body (Find.frame (Q.rebase z σ))
  after-rebase z σ = S.inst (Q.reopen z) σ , refl , tt*

  carry-receipt : ∀ {Γ Δ a} (z : Q.Code {Γ} a) (σ : S.Sub Δ Γ) →
                  M.Run body (Find.frame z) → M.Run body (Find.frame (Q.rebase z σ))
  carry-receipt z σ (t , p , _) =
    S.inst t σ , sym (cong (λ u → Q.emit (S.inst u σ)) (Q.reopen-emit t))
                 ∙ cong (λ c → Q.rebase c σ) p , tt*
