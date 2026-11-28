{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeKeyTraceGridMeaning where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂)
import GenerativeWireImage as Image
import GenerativeKeyCheckpoint as Key
import GenerativeKeyTrace as T
import GenerativeConcurrentKeyTrace as J
import GenerativeKeyTraceGrid as Grid
import GenerativeCheckpointWarrants
import GenerativeRequestSource as Source
import PureLambdaFullCoherence
import GenerativeTelescope as G

private
  remove-prefix : ∀ {A : Type} (xs : List A) {ys zs} → xs ++ ys ≡ xs ++ zs → ys ≡ zs
  remove-prefix [] eq = eq
  remove-prefix (_ ∷ xs) eq = remove-prefix xs (cons-inj₂ eq)

-- Both histories remain distinguishable by observing their first archived
-- occurrence after the common prefix, whatever intermediate words follow.
distinct : ∀ {im} {o : Image.Origin im} {common l r left right}
  (m : Grid.Meeting o common (l ∷ left) (r ∷ right)) →
  common ++ ((l ∷ left) ++ Grid.Meeting.after-left m) ≡
  common ++ ((r ∷ right) ++ Grid.Meeting.after-right m) → ⊥
distinct {common = common} m eq with Grid.Meeting.independent m
... | Grid.row (Grid.each h _) _ =
  J.apart-different h (cong T.Stop.occurrence (cons-inj₁ (remove-prefix common eq)))

-- Compare what the actual audited permit and continuation return in any
-- higher semantic environment. The dependent evidence type is arbitrary.
module Model {ℓ} (K A : Type ℓ) (E : K → A → Type ℓ) where
  private module Coherence = PureLambdaFullCoherence.Model K A
  private module SourceW = GenerativeCheckpointWarrants.Model K A E
  module D = SourceW.D
  module W = SourceW.W

  module At {im} (o : Image.Origin im) {common left right} (m : Grid.Meeting o common left right)
    (ρ : D.Env (Image.Image.spine im)) where
    private
      module M = Grid.Meeting m
      dl = T.directed M.lr
      dr = T.directed M.rl
      module L = Key.Endpoint o M.merged dl
      module R = Key.Endpoint o M.merged dr
      module Orig = Source.Request L.original
      module SL = Source.Request L.source
      module SR = Source.Request R.source

    module Paid (η : W.WEnv L.T ρ) where
      private
        module F = SourceW.Witness o M.merged dl ρ η
        module H = SourceW.Witness o M.merged dr ρ η

      square : F.key-line ≡ H.key-line
      square = Coherence.all-derivations L.direct-key R.direct-key ρ

      same-permit : W.evalW SL.permit-typed ρ η ≡ W.evalW SR.permit-typed ρ η
      same-permit = sym (fromPathP F.sent)
        ∙ cong (λ path → subst (λ k → E k (D.eval Orig.permit ρ)) path (W.evalW Orig.permit-typed ρ η)) square
        ∙ fromPathP H.sent

      module Reply (a : A) (old : E (F.key-line i0) a) (fresh : E (F.key-line i1) a)
        (arrives : PathP (λ i → E (F.key-line i) a) old fresh) where
        private
          arrival = subst (λ p → PathP (λ i → E (p i) a) old fresh) square arrives
          module Left = F.Return a old fresh arrives
          module Right = H.Return a old fresh arrival
          δ = D.extend ρ a
          grants = W.extendW {s = L.T} {A = G.reply SL.key} {ρ = ρ} {x = a} η fresh

        same-callback : W.evalW SL.callback-typed δ grants ≡ W.evalW SR.callback-typed δ grants
        same-callback = sym Left.output ∙ Right.output
