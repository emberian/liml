{-# OPTIONS --cubical --safe --guardedness #-}
module PortCallbackRegraft where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt)
import PortableCallbackRegraft
import PortBranchSeam
import ResidentLanguage
import TypedHandoff as H
import TwoPort as Ports

private
  x = Ports.standard
  module R = ResidentLanguage.Machine Ports.TwoPort H.Address (λ _ q → q) using (signature)
  module P = ResidentLanguage.Machine.P Ports.TwoPort H.Address (λ _ q → q) using (Program; ret)
  module Run = PortableCallbackRegraft.For.Run R.signature H.Address using (Branch)

module Echo (resident : H.Address x → P.Program H.Address x)
  (echo : (v : H.Address x) → resident v ≡ P.ret v) where
  private
    branch : H.Address x → Run.Branch
    branch v = x , resident v
    module Edit = PortableCallbackRegraft.For.Grow R.signature H.Address branch lift (λ _ → tt) Unit (λ _ _ _ _ → Unit)
  module Granted = Edit.Authorized tt (λ _ _ → tt)
  private
    module Seam = PortBranchSeam.Echo resident echo

    collapse : Granted.C.J.Bare.Residual Granted.On.F.old
    collapse = (λ _ → branch (lift false)) , rim
      where
      rim : (b : Bool) → branch (lift b) ≡ branch (lift false)
      rim false = refl
      rim true i = Ports.swap i , Seam.moving i

  rotating-image : Granted.Image
  rotating-image = invEq Granted.survives (collapse , (λ _ _ → tt) , (λ _ _ _ → tt))

  -- Every successful repair identifies the two old continuations. If that
  -- very identification must preserve the stop-world at every instant,
  -- the independent replies give opposite bits at the same cut.
  fixed-clock-impossible : (image : Granted.Image) →
    cong fst (Granted.merge-path image true false refl) ≡ refl → ⊥
  fixed-clock-impossible image = Seam.pinned (Granted.merge-path image true false refl)
