{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeNormalCheck where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
open import GenerativeTelescope
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as S
open import GenerativeTelescopeConversion using (conversion)
open import GenerativeNormalInversion

private variable
  Γ : L.Ctx
  a b : L.Ty
  T : Tel Γ

-- A rejected head cannot be assigned *any* generated family, even by a
-- different derivation at the receiver. A successful head retains its
-- complete formation and typing proof through the ordinary constructors.
data Inspection {Γ a} (T : Tel Γ) (n : L.Ne Γ a) : Type where
  accepted : Has T (synth T n) (L.embedNe n) → Inspection T n
  rejected : (∀ {A} → Has T A (L.embedNe n) → ⊥) → Inspection T n

private
  expect : ∀ {n : L.Ne Γ a} {A} → Form T A → Inspection T n → Dec (Has T A (L.embedNe n))
  expect F (rejected reject) = no reject
  expect {T = T} {n = n} {A} F (accepted h) with conversion (synth T n) A
  ... | yes eq = yes (conv eq F h)
  ... | no reject = no (λ candidate → reject (principal n candidate))

  eliminate : ∀ {f x} (P : Ty Γ (a L.⇒ b)) → Valid T →
    Has T P f → Has T (dom P) x → Has T (atTy (cod P) x) (L.app f x)
  eliminate (pi A B) V f x with S.formation V f
  ... | piF _ F = app F f x

  project-left : ∀ {p} (Q : Ty Γ (a L.⊗ b)) → Valid T →
    Has T Q p → Has T (left Q) (L.firstT p)
  project-left (sigma A B) V p with S.formation V p
  ... | sigmaF F _ = first F p

  project-right : ∀ {p} (Q : Ty Γ (a L.⊗ b)) → Valid T →
    Has T Q p → Has T (atTy (right Q) (L.firstT p)) (L.secondT p)
  project-right (sigma A B) V p with S.formation V p
  ... | sigmaF F G = second F G p

mutual
  check : ∀ {A : Ty Γ a} → Valid T → Form T A → (n : L.Nf Γ a) → Dec (Has T A (L.embed n))
  check V F (L.atomK n) = expect F (inspect V n)
  check V F (L.atomT n) = expect F (inspect V n)
  check V (piF F G) (L.abs n) with check (snocV V F) G n
  ... | yes body = yes (lam F body)
  ... | no reject = no (λ candidate → reject (body-at V candidate))
  check V (sigmaF F G) (L.pairN x y) with check V F x
  ... | no reject = no (λ candidate → reject (first-at candidate))
  ... | yes hx with check V (S.singleForm hx G) y
  ...   | no reject = no (λ candidate → reject (second-at candidate))
  ...   | yes hy = yes (pair G hx hy)

  inspect : Valid T → (n : L.Ne Γ a) → Inspection T n
  inspect V (L.head v) = accepted (var v)
  inspect {T = T} V (f L.· x) with inspect V f
  ... | rejected reject = rejected (deny-call (λ h k → reject h))
  ... | accepted h with check V (function-form (S.formation V h)) x
  ...   | yes k = accepted (eliminate (synth T f) V h k)
  ...   | no reject = rejected (deny-call (λ g k → reject
    (conv (C.eq-sym (dom-cong (principal f g))) (function-form (S.formation V h)) k)))
  inspect {T = T} V (L.firstN p) with inspect V p
  ... | rejected reject = rejected (deny-first reject)
  ... | accepted h = accepted (project-left (synth T p) V h)
  inspect {T = T} V (L.secondN p) with inspect V p
  ... | rejected reject = rejected (deny-second reject)
  ... | accepted h = accepted (project-right (synth T p) V h)
