{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTopReply where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeHandoffScript as S
import GenerativeTelescope as G
import GenerativeEmbedding
import GenerativeWarrants
import DependentInterface
import PureLambdaDenotation
import PureLambdaNormal as L

module Model {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  private
    Ticket = Unit* {ℓ}
    module E = GenerativeEmbedding.Model K Ticket (λ k _ → F k) using (variables; formed; authored; worlds)
    module I = DependentInterface.Model K Ticket using (World; env)
    module W = GenerativeWarrants.Model K Ticket (λ k _ → F k) using (read-enter)
  module D = PureLambdaDenotation.Model K Ticket using (extend; eval)
  key = L.firstT S.pair
  receiving-valid : G.Valid (G.snoc S.Scope (G.reply key))
  receiving-valid = G.snocV S.valid (G.replyF S.project)

  -- Substitution in the type of the *newest* reply warrants it at the
  -- old key. Both renaming paths contract for this projected address.
  abstract
    top : (γ : I.World (E.worlds S.Scope)) (v : F (D.eval key (I.env (E.worlds S.Scope) γ))) →
      fst (E.authored receiving-valid (G.var L.vz)) (γ , tt* , v) ≡ v
    top γ v =
      (λ i → W.read-enter {s = S.Scope} {A = G.reply key} (E.variables S.valid)
        (E.formed (E.variables S.valid) (G.replyF S.project)) γ tt* v i L.vz)
      ∙ cong (λ p → transport (λ i → F (p (~ i))) v) (sym (lUnit refl))
      ∙ transportRefl v
