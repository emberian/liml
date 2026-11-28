{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedForkTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; invEquiv; invEq; retEq; secEq; _∙ₑ_; equivΠCod)
open import Cubical.Foundations.Equiv.Fiberwise using (fiberEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ForkMerge
import ReflectedTicketNaturality

-- The same resident executes on all positions of the merge, even when
-- the ticket family varies between forks and along their recorded seams.
module For {ℓ o n b l r : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           {O : Type o} {N : Type n} {B : Type b} {L : Type l} {R : Type r}
           (old : B → O) (fresh : B → N) where
  module T = ReflectedTicketNaturality.For Atom Edge
  module Shared = ForkMerge.Overlap old fresh

  module At {m : Level} (clock : T.O.Ground m)
            (left : Shared.Common → L) (right : Shared.Common → R) where
    module Ground = T.O.Ground clock
    module P = T.At clock
    module J = Shared.Join left right

    module Carry {a b′ : Atom} (t : P.Resident a b′) (K : J.Space → P.Family) where
      E F : J.Space → Type m
      E = λ z → K z (Ground.point a)
      F = λ z → K z (Ground.point b′)

      run : (z : J.Space) → E z → F z
      run z = P.run t (K z)

      reversible : (z : J.Space) → isEquiv (run z)
      reversible z = subst isEquiv (funExt (P.represents t (K z)))
                           (pathToEquiv (cong (K z) (P.route t)) .snd)

      module M = J.Map {E = E} {F = F} run
      module A = M.Src
      module Z = M.Dst

      -- Execute on an unmerged archive and all of its repair data.
      -- In particular the donor's two-dimensional comparison is carried.
      carry : Σ A.Archive A.Residual → Σ Z.Archive Z.Residual
      carry (archive , repair) = M.archive archive , M.residual archive repair

      private
        via-section : Σ A.Archive A.Residual ≃ Σ Z.Archive Z.Residual
        via-section = invEquiv A.layout ∙ₑ equivΠCod (λ z → run z , reversible z) ∙ₑ Z.layout

        same : (d : Σ A.Archive A.Residual) → via-section .fst d ≡ carry d
        same (a , d) = cong (Z.layout .fst) (funExt (λ z → sym (M.commutes a d z)))

      exact : isEquiv carry
      exact = subst isEquiv (funExt same) (via-section .snd)


      private
        at-ticket : (z : J.Space) → E z ≃ F z
        at-ticket z = run z , reversible z

        module Undo = J.Map {E = F} {F = E} (λ z → invEq (at-ticket z))

        before : (a : A.Archive) → Undo.archive (M.archive a) ≡ a
        before ((s , t′) , kept) i =
          ((λ x → retEq (at-ticket (inl x)) (s x) i) ,
           (λ y → retEq (at-ticket (inr y)) (t′ y) i)) ,
          (λ x j → retEq (at-ticket (push (inl x) j)) (kept x j) i)

        after : (a : Z.Archive) → M.archive (Undo.archive a) ≡ a
        after ((s , t′) , kept) i =
          ((λ x → secEq (at-ticket (inl x)) (s x) i) ,
           (λ y → secEq (at-ticket (inr y)) (t′ y) i)) ,
          (λ x j → secEq (at-ticket (push (inl x) j)) (kept x j) i)

      archived : A.Archive ≃ Z.Archive
      archived = isoToEquiv (iso M.archive Undo.archive after before)

      -- Fix the particular archive the vats already hold. Executing the
      -- term on just the missing evidence is itself reversible, including
      -- the choices of fresh comparisons and their squares.
      repairs : (a : A.Archive) → isEquiv (M.residual a)
      repairs = fiberEquiv A.Residual (λ a → Z.Residual (M.archive a)) M.residual
                  (subst isEquiv (funExt identify) (back .snd))
        where
        change = Σ-cong-equiv-fst {B = Z.Residual} archived
        back = (carry , exact) ∙ₑ invEquiv change
        identify : (x : Σ A.Archive A.Residual)
                 → back .fst x ≡ (fst x , M.residual (fst x) (snd x))
        identify (a , d) = retEq change (a , M.residual a d)
