{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeRequestReceiptCoherence where

open import Cubical.Foundations.Prelude renaming (I to Interval)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Transport using (transport⁻-fillerExt)
import PureLambdaDenotation
import GenerativeTelescope as G
import GenerativeAnnotation as N
import GenerativeAnnotationCheck as C
import GenerativeAnnotationWarrants
import GenerativeAnnotatedRequest as Wire
import GenerativeRequestSource as Source
import GenerativeRequestMeaning

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ)
    (F : Key → Type ℓ) (receipt : (k : Key) → (Σ Ticket (Answers k)) ≃ F k) where
  module M = GenerativeRequestMeaning.Model Key Ticket Answers F receipt
  module W = GenerativeAnnotationWarrants.Model Key Ticket Answers

  private
    authored : ∀ {Γ a} {T : G.Tel Γ} (e : N.ExprCode Γ a) (V X : G.Valid T)
      {A : G.Ty Γ a} (f g : G.Form T A) (p q : Wire.Fits T A e) →
      (γ : M.I.World (M.E.worlds T)) →
      fst (M.E.authored V (C.expected V f e p)) γ ≡ fst (M.E.authored X (C.expected X g e q)) γ
    authored e V X f g p q = W.at-world {h = C.expected V f e p} {k = C.expected X g e q}
      V X (W.expected e V X f g p q)

  -- Both vats receive the same four syntax trees at the same run. Their
  -- independently produced receipts may disagree at every call and cast.
  module At {Γ} (T : G.Tel Γ) (d : Wire.Operands Γ) (V X : G.Valid T)
     (p : Wire.At.Receipt T V d) (q : Wire.At.Receipt T X d)
     (γ : M.I.World (M.E.worlds T)) (anchor : Key) (A : Key → Type ℓ)
     (continue : (k : Key) → F k → M.P.Program A k) where
    private
      module D = Wire.Operands d
      module LP = Wire.At T V d
      module RP = Wire.At T X d
      module L = LP.Receipt p
      module R = RP.Receipt q
      module X₁ = Source.Request L.request
      module X₂ = Source.Request R.request
      module Live = M.At T anchor A continue

    module Left = Live.SourceAt (Live.seal V L.request γ)
    module Right = Live.SourceAt (Live.seal X R.request γ)

    grant : Left.grant ≡ Right.grant
    grant = Left.grant-authored ∙ authored D.permit V X (G.replyF X₁.key-typed)
      (G.replyF X₂.key-typed) L.checked-permit R.checked-permit γ ∙ sym Right.grant-authored

    callback : (u : Ticket) (w : Answers Left.key u) →
      Left.result-evidence u w ≡ Right.result-evidence u w
    callback u w = Left.result-authored u w ∙
      authored D.callback Left.bound Right.bound (G.replyF X₁.destination-typed)
        (G.replyF X₂.destination-typed) L.checked-callback R.checked-callback (γ , u , w)
      ∙ sym (Right.result-authored u w)

    -- The equality is pointwise throughout the recorded normalization
    -- path. It covers a changing key, any incoming evidence in its fiber,
    -- and the actual resident continuation produced from the callback.
    grant-line : (i : Interval) → Left.grant-line i ≡ Right.grant-line i
    grant-line i j = fst (receipt (Left.key-path i))
      (M.D.normalization (N.term D.permit) Left.ρ i ,
        transport-filler (λ k → Answers (Left.key-path k)
          (M.D.normalization (N.term D.permit) Left.ρ k)) (grant j) i)

    result : (i : Interval) (v : F (Left.key-path i)) → Left.result i v ≡ Right.result i v
    result i v j = fst (receipt (Left.stop i v))
      (Left.result-token u i , transport-filler
        (λ k → Answers (Left.loc u k) (Left.result-token u k)) (callback u old j) i)
      where
      u = fst (Left.unpack i v)
      old = transport⁻-fillerExt (λ k → Answers (Left.key-path k) u) i (snd (Left.unpack i v))

    dispatch : (i : Interval) → Left.dispatch i ≡ Right.dispatch i
    dispatch i j = grant-line i j , Left.stop i , (λ v → continue (Left.stop i v) (result i v j))
