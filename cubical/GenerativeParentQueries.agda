{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeParentQueries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; invEq; idEquiv; equivΠ; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
import GenerativeAnnotatedScope as C
import GenerativeSupportMask as M
import GenerativeCaptureSquare
import GenerativeUnpinnedCapture
import GenerativeSliceWorlds
import GenerativeFullParentCapture
import GenerativeProjectionLogic
import GenerativeProjectionCharts
open import GenerativeSupportClosure using (Closed)

private
  module Check {ℓ l} {F R : Type ℓ} (e : F ≃ R) (Q : F → Type l) where
    some : (Σ[ r ∈ R ] Q (invEq e r)) ≃ Σ F Q
    some = Σ-cong-equiv-fst {B = Q} (invEquiv e)

    every : ((r : R) → Q (invEq e r)) ≃ ((z : F) → Q z)
    every = equivΠ {B' = Q} (invEquiv e) (λ _ → idEquiv _)

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private
    module World = GenerativeCaptureSquare.Model Key Ticket Answers using (module At)
    module Branch = GenerativeUnpinnedCapture.Model Key Ticket Answers using (module Branches)
    module Single = GenerativeSliceWorlds.Model Key Ticket Answers using (module At)
    module Parent = GenerativeFullParentCapture.Model Key Ticket Answers using (module At)

  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    private module V = World.At s m n h k using (all; ok-all; U; W; E)
    private module B = Branch.Branches s m n h k using (left; right; views; residual)
    private module P = Parent.At s m n h k using (expose; Omitted; module Outside; module Arrivals)
    private module S = Single.At s V.all V.ok-all using (Full; Repairs; project; world-extensions)
    View = V.W × V.E

    Repairs : View → Type ℓ
    Repairs (x , y) = Σ (P.Arrivals.Match x y) (P.Arrivals.Fees x y)
    extensions : (z : View) → fiber P.expose z ≃ Repairs z
    extensions (x , y) = P.Arrivals.parents x y

    module Direct = GenerativeProjectionLogic.Along P.expose Repairs extensions
      using (restore; pull; some; every; left-adjoint; right-adjoint; some-map; every-map)
    module Hide = GenerativeProjectionCharts.Projection S.project S.Repairs S.world-extensions
      using (module Old; module Then)
    module Two = Hide.Then B.views (λ z → B.left (fst z) ≡ B.right (snd z))
      (λ z → B.residual (fst z) (snd z)) using (module Middle; module Both; backward; some-compose; every-compose)

    -- A query about the original parent may be asked after the branches
    -- have reconciled. Evaluation in one step agrees with asking first
    -- about the union, then about all of the parent worlds it can reopen.
    some-staged : ∀ {l} (Q : S.Full → Type l) (z : View) →
      Direct.some Q z ≃ Two.Middle.some (Hide.Old.some Q) z
    some-staged Q z = Check.some (extensions z) (λ r → Q (fst r))
      ∙ₑ invEquiv (Check.some (invEquiv (Two.backward z)) (λ r → Q (fst r))) ∙ₑ Two.some-compose Q z

    every-staged : ∀ {l} (Q : S.Full → Type l) (z : View) →
      Direct.every Q z ≃ Two.Middle.every (Hide.Old.every Q) z
    every-staged Q z = Check.every (extensions z) (λ r → Q (fst r))
      ∙ₑ invEquiv (Check.every (invEquiv (Two.backward z)) (λ r → Q (fst r))) ∙ₑ Two.every-compose Q z

    -- A stronger observation can also read the branch tracks. It takes
    -- the full reconstruction as input, including the path from its pair
    -- of projected worlds back to these exact two independent arrivals.
    module Provenance {l} (x : V.W) (y : V.E) (Q : fiber P.expose (x , y) → Type l) where
      private module Pay = P.Arrivals x y using (Match; parents; union)
      private
        Due : Pay.Match → P.Omitted → Type ℓ
        Due p = P.Outside.Warrants (Pay.union p)
        at : (p : Pay.Match) (d : P.Omitted) → Due p d → Type l
        at p d h = Q (invEq Pay.parents (p , d , h))
        Applied : Repairs (x , y) → Type l
        Applied (p , d , h) = at p d h

      some : Σ (fiber P.expose (x , y)) Q ≃
        (Σ[ p ∈ Pay.Match ] Σ[ d ∈ P.Omitted ] Σ[ h ∈ Due p d ] at p d h)
      some = invEquiv (Check.some Pay.parents Q) ∙ₑ isoToEquiv (iso
        {A = Σ (Repairs (x , y)) Applied}
        {B = Σ[ p ∈ Pay.Match ] Σ[ d ∈ P.Omitted ] Σ[ h ∈ Due p d ] at p d h}
        (λ { ((p , d , h) , q) → p , d , h , q }) (λ { (p , d , h , q) → (p , d , h) , q })
        (λ _ → refl) (λ _ → refl))

      every : ((r : fiber P.expose (x , y)) → Q r) ≃
        ((p : Pay.Match) (d : P.Omitted) (h : Due p d) → at p d h)
      every = invEquiv (Check.every Pay.parents Q) ∙ₑ isoToEquiv (iso
        {A = (r : Repairs (x , y)) → Applied r}
        {B = (p : Pay.Match) (d : P.Omitted) (h : Due p d) → at p d h}
        (λ f p d h → f (p , d , h)) (λ f → λ { (p , d , h) → f p d h })
        (λ _ → refl) (λ _ → refl))
