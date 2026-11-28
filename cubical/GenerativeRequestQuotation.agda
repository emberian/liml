{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestQuotation where

open import Cubical.Foundations.Prelude
open import GenerativeAnnotation using (term)
import GenerativeAnnotationQuotation as Q
import GenerativeAnnotatedRequest as Raw
import GenerativeRequestSource as S
import GenerativeTelescope as G
import GenerativeTelescopeActions as Eq
import GenerativeRequestGate as Gate

-- Retain the four source programs before reducing redexes. Each annotation
-- is obtained from the actual typing derivation, including conversions at
-- intermediate calls. Receivers reconstruct the license under their own cut.
module Sender {Γ} {T : G.Tel Γ} (valid : G.Valid T) (f : S.Request T) where
  open S.Request f

  module K = Q.TermImage (Q.quoteE key-typed)
  module W = Q.TermImage (Q.quoteE permit-typed)
  module D = Q.TermImage (Q.quoteE destination-typed)
  module C = Q.TermImage (Q.quoteE callback-typed)

  wire : Raw.Operands Γ
  wire = Raw.frame K.code W.code D.code C.code

  module R = Raw.At T valid wire

  -- The two scoped operands were quoted in the source telescope with the
  -- written key. Transport to the receiver's binder follows its quotation.
  licensed : R.Receipt
  licensed = R.checked
    (K.checked , Eq.eq-path K.principal)
    (W.checked , Eq.eq-path (W.principal ∙ cong G.reply (sym K.erases)))
    (subst (λ k → Raw.Fits (G.snoc T (G.reply k)) G.name D.code) (sym K.erases)
      (D.checked , Eq.eq-path D.principal))
    (subst (λ k → Raw.Fits (G.snoc T (G.reply k)) (G.reply (term D.code)) C.code) (sym K.erases)
      (C.checked , Eq.eq-path (C.principal ∙ cong G.reply (sym D.erases))))

  receives : R.grade R.receive ≡ Gate.ready
  receives = R.complete R.receive licensed

  -- Proof reconstruction may build another derivation. All four original
  -- programs survive the round trip even for a non-normal request key.
  module Returned (r : R.Receipt) where
    module B = S.Request (R.Receipt.request r)

    key-returned : B.key ≡ key
    key-returned = K.erases

    warrant-returned : B.permit ≡ permit
    warrant-returned = W.erases

    destination-returned : B.destination ≡ destination
    destination-returned = D.erases

    callback-returned : B.callback ≡ callback
    callback-returned = C.erases
