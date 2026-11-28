{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedEcho where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.Data.Unit.Base using (tt*)
import ReflectedRelationBase

-- Request a ticket at q, resume at q, and export the ticket at the final
-- cut. Both the warrant and the answer are terms in the reflected syntax.
module Over {ℓ : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module O = ReflectedRelationBase.Over Atom Edge
  module S = O.S

  module Resident {Γ : S.Con} (x q : S.Key Γ)
                  (warrant : S.Tm Γ (S.reply (S.gate x q))) where
    Δ = Γ S.▻ S.reply q
    route : S.Key Δ
    route = S.at q S.drop

    output : S.Ty (S.names Γ)
    output = S.reply S.last

    private
      -- Keep the five conversions separate. Each one computes to a
      -- constant family of ticket types in every ground interpretation.
      abstract
        cast : ∀ {a b : S.Ty Δ} → a ≡ b → S.Tm Δ a → S.Tm Δ b
        cast = subst (S.Tm Δ)

        cast-path : ∀ {a b : S.Ty Δ} (p : a ≡ b) (t : S.Tm Δ a) →
                    PathP (λ i → S.Tm Δ (p i)) t (cast p t)
        cast-path = subst-filler (S.Tm Δ)

      project = S.reply-pull q (S.drop {a = S.reply q})
      final-key = sym (cong S.reply (S.last-plug route))
      final-reply = sym (S.reply-pull S.last (S.plug route))
      lift-key = sym (cong (λ k → S.pull (S.reply k) (S.plug route))
                           (S.last-lift (S.drop {a = S.reply q})))
      lift-reply = sym (cong (λ a → S.pull a (S.plug route))
                             (S.reply-pull S.last (S.lift-name (S.drop {a = S.reply q}))))

      ticket = cast project S.var
      at-final = cast final-key ticket
      after-plug = cast final-reply at-final
      after-lift = cast lift-key after-plug
      returned = cast lift-reply after-lift

    clause : S.Clause x output q
    clause = warrant , route , S.done returned

    echo : S.Cmd Γ x output
    echo = S.assemble clause

    module At {m} (G : O.Ground m) (γ : O.Sem.Env G Γ) where
      module M = O.Sem G

      program = M.execute echo γ

      run : O.Ground.Ticket G (M.val-key q γ) → M.P.Play program
      run answer = answer , tt*

      final-cut : (ρ : M.P.Play program) → M.P.end program ρ ≡ M.val-key q γ
      final-cut _ = refl

      -- This holds for every play, including those introduced by a larger
      -- ticket family. No discreteness condition is imposed on that family.
      value-is-answer : (ρ : M.P.Play program) → M.P.value program ρ ≡ fst ρ
      value-is-answer (answer , _) = sym
        (step project S.var ∙ step final-key ticket ∙ step final-reply at-final
         ∙ step lift-key after-plug ∙ step lift-reply after-lift)
        where
        step : ∀ {a b : S.Ty Δ} (p : a ≡ b) (t : S.Tm Δ a) →
               PathP (λ i → M.El (p i) (γ , answer)) (M.val t (γ , answer))
                     (M.val (cast p t) (γ , answer))
        step p t i = M.val (cast-path p t i) (γ , answer)

      private
        Ticket = O.Ground.Ticket G (M.val-key q γ)

      -- Returning the actual value classifies the entire play, including
      -- its higher paths. A caller can use any proof-relevant observation.
      output-equiv : M.P.Play program ≃ Ticket
      output-equiv = M.P.value program ,
        subst isEquiv (sym (funExt value-is-answer))
              (snd (isoToEquiv (iso fst run (λ _ → refl) (λ _ → refl))))

      diamond-output : ∀ {o} (B : Ticket → Type o) →
        M.P.Diamond program (λ ρ → B (M.P.value program ρ)) ≃ Σ Ticket B
      diamond-output B = Σ-cong-equiv-fst {B = B} output-equiv

      box-output : ∀ {o} (B : Ticket → Type o) →
        M.P.Box program (λ ρ → B (M.P.value program ρ)) ≃ ((v : Ticket) → B v)
      box-output B = compEquiv
        (equivΠCod (λ ρ → pathToEquiv (cong B (value-is-answer ρ))))
        (isoToEquiv (iso (λ all v → all (run v)) (λ all ρ → all (fst ρ))
                         (λ _ → refl) (λ _ → refl)))
