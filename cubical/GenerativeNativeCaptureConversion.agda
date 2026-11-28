{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNativeCaptureConversion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.List.Base using (List; _∷_; _++_; map; length)
import PureLambdaSyntax as L
import PureLambdaStructure as St
import PureLambdaEquations as Eq
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as Z
import GenerativeRequestSource as S
import GenerativeRequestSubstitution as Move
import GenerativeRequestReceiver as Receiver
import GenerativeGroundSelectors as Q
import GenerativeGroundOwnership as O
import GenerativeGroundStore as Store
import GenerativeNativeImage as Native

-- Both endpoints must be admitted dependent frames. The equations cover
-- the original source terms, before closure conversion. The call and the
-- two reply-bound terms use different lifted substitutions.
record Conversion {Γ} {T : G.Tel Γ} (src dst : S.Request T) : Type where
  constructor converts
  private module A = S.Request src
  private module B = S.Request dst
  field
    key : A.key L.≈ B.key
    permit : A.permit L.≈ B.permit
    destination : A.destination L.≈ B.destination
    callback : A.callback L.≈ B.callback

module Capture {Γ Δ} {T : G.Tel Γ} {U : G.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit T U σ) where
  close : S.Request T → S.Request U
  close = Move.substitute {T = T} {U} σ fit

  written : (src dst : S.Request T) → Conversion src dst → Q.operands (close src) ≡ Q.operands (close dst)
  written src dst e i = Receiver.frame
    (Eq.nf-invariant (St.subst-eq σ (Conversion.key e)) i)
    (Eq.nf-invariant (St.subst-eq σ (Conversion.permit e)) i)
    (Eq.nf-invariant (St.subst-eq (L.liftS σ) (Conversion.destination e)) i)
    (Eq.nf-invariant (St.subst-eq (L.liftS σ) (Conversion.callback e)) i)

  selectors : (g : Q.Ground Δ) (src dst : S.Request T) → Conversion src dst →
    Q.lower g (close src) ≡ Q.lower g (close dst)
  selectors g src dst e = cong (Q.compress g) (written src dst e)

  image : (g : Q.Ground Δ) (v : G.Valid U) (src dst : S.Request T) (e : Conversion src dst)
    (ρ : Store.D.Env Δ) (home : Bool) (route : List Bool) →
    Native.packet g v (close src) ρ home route ≡ Native.packet g v (close dst) ρ home route
  image g v src dst e ρ home route = cong (λ slots → Q.words slots ++ (Native.bit home ∷ length route ∷
    (map Native.bit route ++ (Store.width layout ∷ Store.rows layout ρ)))) (selectors g src dst e)
    where layout = O.lower-layout g U
