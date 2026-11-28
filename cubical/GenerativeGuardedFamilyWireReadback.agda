{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeGuardedFamilyWireReadback where

open import Cubical.Foundations.Prelude
import PureLambdaSyntax as L
import PureLambdaStructure as Eq
import PureLambdaSoundness as NF
import GenerativeAnnotation as Ann
import GenerativeTelescope as G
import GenerativeObservationSource as S
import GenerativeObservationArchive as A
import GenerativeObservationDispatch as Dispatch
import GenerativePaidConversion
import GenerativeRelatedEnvironments
import GenerativeGuardedFamily as Lang
import GenerativeGuardedFamilyMeaning as Sem
import GenerativeGuardedFamilyWireSubject as Raw
import GenerativeGuardedFamilyWire as Wire

module Model {ℓ} (sig : Lang.Signature) (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  module F = Lang.Language sig
  module M = Dispatch.Model F.Method K T Answers using (module D; module W; Paid; value)
  module Meaning = Sem.Over sig K M.Paid
  private
    module Law = GenerativePaidConversion.Model K T Answers using (agreement)
    module Env = GenerativeRelatedEnvironments.Model K T Answers using (same-slots)

  module At {Γ} (s : G.Tel Γ) (V : G.Valid s) (ρ : M.D.Env Γ) (η : M.W.WEnv s ρ) where
    module W = Wire.Language.At sig s V
    open F using (map-family; map-scope; Family; Scope; Authored; Telescope)

    realize : S.Operand s → M.Paid
    realize p = M.value p ρ η

    private
      paid-path : {p q : S.Operand s} → S.Operand.key p L.≈ S.Operand.key q →
        S.Operand.ticket p L.≈ S.Operand.ticket q → realize p ≡ realize q
      paid-path {p} {q} k t i = M.D.sound k ρ i , M.D.sound t ρ i ,
        Law.agreement V V (G.eq-reply k) t (S.Operand.paid p) (S.Operand.paid q)
          ρ η η (Env.same-slots s ρ η) i

    returned : (p : S.Operand s) (h : W.R.Opening (W.Written.packet p)) →
      realize (W.R.reopen V h) ≡ realize p
    returned p h = paid-path {W.R.reopen V h} {p}
      (Eq.eq-path (W.Written.returned-key p h)) (Eq.eq-path (W.Written.returned-ticket p h))

    reread : (w : Raw.Packet) (h k : W.R.Opening w) → realize (W.R.reopen V h) ≡ realize (W.R.reopen V k)
    reread w h k = paid-path {W.R.reopen V h} {W.R.reopen V k}
      (Eq.eq-path (cong (λ d → Ann.term (fst d)) e)) (Eq.eq-path (cong (λ d → Ann.term (snd d)) e))
      where e = W.R.parsed-equal h k

    normalized : (p : S.Operand s) (h : A.At.InputOK s (A.quoteInput p)) →
      realize (A.At.openInput s (A.quoteInput p) h) ≡ realize p
    normalized p h = sym (paid-path {p} {A.At.openInput s (A.quoteInput p) h}
      (NF.normalizes (S.Operand.key p)) (NF.normalizes (S.Operand.ticket p)))

    private
      module Annotated = W.Annotated.Map (λ _ → W.R.reopen V) realize
      module Returned = W.Packet.Returned (λ _ h → realize (W.R.reopen V h)) realize returned
      module Recheck = W.Annotated.Recheck (λ _ h → realize (W.R.reopen V h)) reread
      module Normal = W.Normal.Map (A.At.openInput s) realize
      module Read = W.NormalImage.Returned (λ p h → realize (A.At.openInput s p h)) realize normalized

    raw-family : ∀ {Ω} (a : Authored s Ω) (h : W.Annotated.FamilyOK (map-family W.Written.packet a)) →
      map-family realize (W.Reopen.family _ h) ≡ map-family realize a
    raw-family a h = Annotated.family-map _ h ∙ Returned.family a h

    raw-scope : ∀ {Ω} (t : Telescope s Ω) (h : W.Annotated.ScopeOK (map-scope W.Written.packet t)) →
      map-scope realize (W.Reopen.scope _ h) ≡ map-scope realize t
    raw-scope t h = Annotated.scope-map _ h ∙ Returned.scope t h

    recheck-family : ∀ {Ω} (a : Family Raw.Packet Ω) (h k : W.Annotated.FamilyOK a) →
      map-family realize (W.Reopen.family a h) ≡ map-family realize (W.Reopen.family a k)
    recheck-family a h k = Annotated.family-map a h ∙ Recheck.family a h k ∙ sym (Annotated.family-map a k)

    recheck-scope : ∀ {Ω} (t : Scope Raw.Packet Ω) (h k : W.Annotated.ScopeOK t) →
      map-scope realize (W.Reopen.scope t h) ≡ map-scope realize (W.Reopen.scope t k)
    recheck-scope t h k = Annotated.scope-map t h ∙ Recheck.scope t h k ∙ sym (Annotated.scope-map t k)

    -- This also allows the receiving normal syntax to be presented by a
    -- path. All of its checks can have been performed independently.
    normal-family : ∀ {Ω} (a : Authored s Ω) {w : Family (A.Input Γ) Ω} →
      map-family A.quoteInput a ≡ w → (h : W.Normal.FamilyOK w) →
      map-family realize (W.OpenNormal.family w h) ≡ map-family realize a
    normal-family a = J (λ w _ → (h : W.Normal.FamilyOK w) →
      map-family realize (W.OpenNormal.family w h) ≡ map-family realize a)
      (λ h → Normal.family-map _ h ∙ Read.family a h)

    normal-scope : ∀ {Ω} (t : Telescope s Ω) {w : Scope (A.Input Γ) Ω} →
      map-scope A.quoteInput t ≡ w → (h : W.Normal.ScopeOK w) →
      map-scope realize (W.OpenNormal.scope w h) ≡ map-scope realize t
    normal-scope t = J (λ w _ → (h : W.Normal.ScopeOK w) →
      map-scope realize (W.OpenNormal.scope w h) ≡ map-scope realize t)
      (λ h → Normal.scope-map _ h ∙ Read.scope t h)

    -- On any accepted packet, compare the full paid meaning of its raw
    -- source to an independent opening of its normal image. No sender is
    -- needed for this direction, and no assumption makes warrants sets.
    family-readback : ∀ {Ω} (a : Family Raw.Packet Ω) (h : W.Annotated.FamilyOK a)
      (n : W.Normal.FamilyOK (W.Normalize.family a h)) →
      map-family realize (W.OpenNormal.family _ n) ≡ map-family realize (W.Reopen.family a h)
    family-readback a h = normal-family (W.Reopen.family a h) (W.family-normal a h)

    scope-readback : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : W.Annotated.ScopeOK t)
      (n : W.Normal.ScopeOK (W.Normalize.scope t h)) →
      map-scope realize (W.OpenNormal.scope _ n) ≡ map-scope realize (W.Reopen.scope t h)
    scope-readback t h = normal-scope (W.Reopen.scope t h) (W.scope-normal t h)

    -- A sender quotes the original typing derivations. Both readers choose
    -- evidence independently, before and after normalization respectively.
    authored-family : ∀ {Ω} (a : Authored s Ω)
      (h : W.Annotated.FamilyOK (map-family W.Written.packet a))
      (n : W.Normal.FamilyOK (W.Normalize.family _ h)) →
      map-family realize (W.OpenNormal.family _ n) ≡ map-family realize a
    authored-family a h n = family-readback (map-family W.Written.packet a) h n ∙ raw-family a h

    authored-scope : ∀ {Ω} (t : Telescope s Ω)
      (h : W.Annotated.ScopeOK (map-scope W.Written.packet t))
      (n : W.Normal.ScopeOK (W.Normalize.scope _ h)) →
      map-scope realize (W.OpenNormal.scope _ n) ≡ map-scope realize t
    authored-scope t h n = scope-readback (map-scope W.Written.packet t) h n ∙ raw-scope t h

    module Installed (table : Meaning.Registry) where
      module Vm = Meaning.At table

      -- The proof types themselves move through the square. Its horizontal
      -- edge is readback of all actual warrants; its vertical edges may
      -- retarget the cut and the previously observed values concurrently.
      family-square : ∀ {Ω} (a : Family Raw.Packet Ω) (h : W.Annotated.FamilyOK a)
        (n : W.Normal.FamilyOK (W.Normalize.family a h))
        {c d : K} (cut : c ≡ d) {ξ ζ : Vm.Values Ω} (values : Path (Vm.Values Ω) ξ ζ) →
        let line = family-readback a h n in
        Square (λ i → Vm.Holds (line i) c ξ) (λ i → Vm.Holds (line i) d ζ)
          (λ j → Vm.Holds (line i0) (cut j) (values j)) (λ j → Vm.Holds (line i1) (cut j) (values j))
      family-square a h n cut values j i = Vm.Holds (family-readback a h n i) (cut j) (values j)

      scope-square : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : W.Annotated.ScopeOK t)
        (n : W.Normal.ScopeOK (W.Normalize.scope t h))
        {c d : K} (cut : c ≡ d) {ξ ζ : Vm.Values Ω} (values : Path (Vm.Values Ω) ξ ζ) →
        let line = scope-readback t h n in
        Square (λ i → Vm.Due (line i) c ξ) (λ i → Vm.Due (line i) d ζ)
          (λ j → Vm.Due (line i0) (cut j) (values j)) (λ j → Vm.Due (line i1) (cut j) (values j))
      scope-square t h n cut values j i = Vm.Due (scope-readback t h n i) (cut j) (values j)

      worlds : ∀ {Ω} (t : Scope Raw.Packet Ω) (h : W.Annotated.ScopeOK t)
        (n : W.Normal.ScopeOK (W.Normalize.scope t h)) {c d : K} (cut : c ≡ d) →
        Vm.World (map-scope realize (W.OpenNormal.scope _ n)) c ≡ Vm.World (map-scope realize (W.Reopen.scope t h)) d
      worlds t h n cut i = Vm.World (scope-readback t h n i) (cut i)
