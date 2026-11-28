{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeHandoffPermit where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Transport using (transport⁻Transport)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import GenerativeHandoffScript as S
import GenerativeTelescope as G
import GenerativeEmbedding
import GenerativeWarrants
import DependentInterface
import PureLambdaSyntax as L

module Model {ℓ} (K : Type ℓ) (F : K → Type ℓ) where
  private
    T = Unit* {ℓ}
    module B = GenerativeEmbedding.Model K T (λ k _ → F k) using (variables; formed; worlds; authored)
    module I = DependentInterface.Model K T using (World; env)
    module W = GenerativeWarrants.Model K T (λ k _ → F k) using (atLine; read-enter; read-term)
  module From (x : K) (sent : F x) where
    γ : I.World (B.worlds S.Scope)
    γ = (tt* , x , tt*) , tt* , sent
    private
      ρ = I.env (B.worlds S.Scope) γ
      key-scope = G.snocV G.rootV G.nameF
      vars = B.variables S.valid
      before : I.World (B.worlds S.Keys)
      before = tt* , x , tt*
      permit = G.second G.nameF (G.replyF (G.var L.vz)) S.packet

    -- Read the warrant that physically occupies the last slot. The
    -- weakening in this particular declaration induces the reflexive key.
    abstract
      lexical : fst (vars L.vz) γ ≡ sent
      lexical =
        (λ i → W.read-enter {s = S.Keys} {A = G.reply (L.var L.vz)} (B.variables key-scope)
          (B.formed {T = S.Keys} (B.variables key-scope) (G.replyF (G.var L.vz))) before tt* sent i L.vz)
        ∙ cong (λ p → transport (λ i → F (p (~ i))) sent) (sym (lUnit refl))
        ∙ transportRefl sent

      -- Building the dependent pair and projecting its second component
      -- introduce opposite casts. They cancel on the actual inhabitant.
      permit-value : fst (B.authored S.valid permit) γ ≡ sent
      permit-value = W.read-term permit vars γ
        ∙ transport⁻Transport (W.atLine (G.reply (L.var L.vz)) S.address ρ tt*) (fst (vars L.vz) γ)
        ∙ lexical
