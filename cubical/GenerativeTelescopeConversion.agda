{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeConversion where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no; Discrete→isSet)
import Cubical.HITs.SetQuotients as Q
import PureLambdaNormal as L
import PureLambdaCompare as C
import PureLambdaEquations as E
import PureLambdaSoundness as S
import PureLambdaStability as T
open import GenerativeTelescope using (Ty; name; reply; pi; sigma; _≅_; eq-name; eq-reply; eq-pi; eq-sigma)
import GenerativeTelescopeActions as A

private variable
  Γ : L.Ctx
  a : L.Ty

-- The arity fixes every constructor except the written keys indexing
-- replies. A codomain key is read back in the scope of its own binder.
Normal : L.Ctx → L.Ty → Type
Normal Γ L.key = Unit
Normal Γ L.ticket = L.Nf Γ L.key
Normal Γ (a L.⇒ b) = Normal Γ a × Normal (Γ L.▻ a) b
Normal Γ (a L.⊗ b) = Normal Γ a × Normal (Γ L.▻ a) b

read : Ty Γ a → Normal Γ a
read name = tt
read (reply k) = L.nf k
read (pi A B) = read A , read B
read (sigma A B) = read A , read B

emit : (a : L.Ty) → Normal Γ a → Ty Γ a
emit L.key n = name
emit L.ticket n = reply (L.embed n)
emit (a L.⇒ b) (A , B) = pi (emit a A) (emit b B)
emit (a L.⊗ b) (A , B) = sigma (emit a A) (emit b B)

normal : Ty Γ a → Ty Γ a
normal {a = a} A = emit a (read A)

sound : (A : Ty Γ a) → A ≅ normal A
sound name = eq-name
sound (reply k) = eq-reply (S.normalizes k)
sound (pi A B) = eq-pi (sound A) (sound B)
sound (sigma A B) = eq-sigma (sound A) (sound B)

stable : (a : L.Ty) (n : Normal Γ a) → read (emit a n) ≡ n
stable L.key n = refl
stable L.ticket n = T.normal-stable n
stable (a L.⇒ b) (A , B) i = stable a A i , stable b B i
stable (a L.⊗ b) (A , B) i = stable a A i , stable b B i

invariant : {A B : Ty Γ a} → A ≅ B → read A ≡ read B
invariant eq-name = refl
invariant (eq-reply e) = E.nf-invariant e
invariant (eq-pi p q) i = invariant p i , invariant q i
invariant (eq-sigma p q) i = invariant p i , invariant q i

complete : (A B : Ty Γ a) → read A ≡ read B → A ≅ B
complete {a = a} A B p = A.eq-trans (sound A)
  (A.eq-trans (A.eq-path (cong (emit a) p)) (A.eq-sym (sound B)))

normal-eq : {A B : Ty Γ a} → A ≅ B → normal A ≡ normal B
normal-eq {a = a} e = cong (emit a) (invariant e)

idempotent : (A : Ty Γ a) → normal (normal A) ≡ normal A
idempotent A = sym (normal-eq (sound A))

under-substitution : ∀ {Δ} (σ : L.Sub Γ Δ) (A : Ty Γ a) →
  normal (GenerativeTelescope.subTy σ (normal A)) ≡ normal (GenerativeTelescope.subTy σ A)
under-substitution σ A = sym (normal-eq (A.sub-eq σ (sound A)))

discrete : (Γ : L.Ctx) (a : L.Ty) → Discrete (Normal Γ a)
discrete Γ L.key x y = yes (isPropUnit x y)
discrete Γ L.ticket = C.nfDiscrete
discrete Γ (a L.⇒ b) = discreteΣ (discrete Γ a) (λ _ → discrete (Γ L.▻ a) b)
discrete Γ (a L.⊗ b) = discreteΣ (discrete Γ a) (λ _ → discrete (Γ L.▻ a) b)

conversion : (A B : Ty Γ a) → Dec (A ≅ B)
conversion {Γ} {a} A B with discrete Γ a (read A) (read B)
... | yes p = yes (complete A B p)
... | no k = no (λ e → k (invariant e))

-- Only the *presentation of type codes* is set-quotiented. Values over a
-- code and paths of their warrants have no truncation in this theorem.
presented : (Ty Γ a Q./ _≅_) ≃ Normal Γ a
presented {Γ} {a} = isoToEquiv (iso
  (Q.rec (Discrete→isSet (discrete Γ a)) read (λ A B → invariant))
  (λ n → Q.[ emit a n ]) (stable a)
  (Q.elimProp (λ z → Q.squash/ _ z) (λ A → sym (Q.eq/ A _ (sound A)))))
