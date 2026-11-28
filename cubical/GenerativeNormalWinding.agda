{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalWinding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Sigma.Properties using (Σ-contractFst)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Int.Properties using (isSetℤ)
open import Cubical.HITs.S1.Base using (S¹; base; basedΩS¹≡ℤ)
open import Cubical.HITs.S1.Properties using (isConnectedS¹)
import Cubical.HITs.PropositionalTruncation as Trunc
import PureLambdaNormal as L
import PureLambdaCompare as Syntax
import GenerativeTelescope as G
import GenerativeNormalReceiptLoops

-- A real open program returns its received ticket. Its normal code is a
-- single variable. The corresponding saved resident has integer-many
-- coherent self-identifications, even with its whole context included.
module Circle where
  private module M = GenerativeNormalReceiptLoops.Model Unit Unit (λ _ _ → S¹) using (module B; module At)
  names = G.snoc G.root G.name
  saved = G.snoc names (G.reply (L.var L.vz))
  family = G.lookup saved L.vz
  valid : G.Valid saved
  valid = G.snocV (G.snocV G.rootV G.nameF) (G.replyF (G.var L.vz))
  body : L.Nf (L.∅ L.▻ L.key L.▻ L.ticket) L.ticket
  body = L.atomT (L.head L.vz)
  typed : G.Has saved family (L.embed body)
  typed = G.var L.vz

  module Image = M.At saved family using (saved; compare; support)
  image = Image.saved {body} valid typed
  World = M.B.I.World (M.B.worlds saved)
  at : S¹ → World
  at x = (tt* , tt , tt*) , tt , x

  -- An integer observable over this connected world is constant. This
  -- is the sole point at which a propositionally truncated path is used.
  private
    constant : (f : World → ℤ) (γ : World) → f (at base) ≡ f γ
    constant f ((tt* , tt , tt*) , tt , x) = Trunc.rec (isSetℤ _ _) (cong (λ z → f (at z))) (isConnectedS¹ x)

    sections : (World → ℤ) ≃ ℤ
    sections = isoToEquiv (iso (λ f → f (at base)) (λ z _ → z) (λ _ → refl) (λ f → funExt (constant f)))

  windings : (image ≡ image) ≃ ℤ
  windings = Image.compare {body} {body} valid valid typed typed
    ∙ₑ Σ-contractFst (refl , Syntax.nfSet body body refl)
    ∙ₑ equivΠCod (λ γ → pathToEquiv (basedΩS¹≡ℤ (Image.support {body} valid typed γ)))
    ∙ₑ sections

