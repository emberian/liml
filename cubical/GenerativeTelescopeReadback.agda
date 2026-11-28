{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeTelescopeReadback where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no; Discrete→isSet)
import Cubical.HITs.SetQuotients as Q
import PureLambdaNormal as L
open import GenerativeTelescope
open import GenerativeTelescopeContext
import GenerativeTelescopeConversion as C
import GenerativeTelescopeSubstitution as S
import GenerativeReadback as R

private variable
  Γ : L.Ctx
  a : L.Ty
  T : Tel Γ
  A : Ty Γ a

-- The predecessor is part of the normal presentation. Each next field
-- records its normal dependent keys in precisely that predecessor's scope.
Normal : L.Ctx → Type
Normal L.∅ = Unit
Normal (Γ L.▻ a) = Normal Γ × C.Normal Γ a

read : Tel Γ → Normal Γ
read root = tt
read (snoc T A) = read T , C.read A

emit : (Γ : L.Ctx) → Normal Γ → Tel Γ
emit L.∅ _ = root
emit (Γ L.▻ a) (T , A) = snoc (emit Γ T) (C.emit a A)

normal : Tel Γ → Tel Γ
normal {Γ} T = emit Γ (read T)

sound : (T : Tel Γ) → T ≋ normal T
sound root = same-root
sound (snoc T A) = same-snoc (sound T) (C.sound A)

invariant : {T U : Tel Γ} → T ≋ U → read T ≡ read U
invariant same-root = refl
invariant (same-snoc p q) i = invariant p i , C.invariant q i

stable : (Γ : L.Ctx) (n : Normal Γ) → read (emit Γ n) ≡ n
stable L.∅ n = refl
stable (Γ L.▻ a) (T , A) i = stable Γ T i , C.stable a A i

discrete : (Γ : L.Ctx) → Discrete (Normal Γ)
discrete L.∅ x y = yes (isPropUnit x y)
discrete (Γ L.▻ a) = discreteΣ (discrete Γ) (λ _ → C.discrete Γ a)

complete : (T U : Tel Γ) → read T ≡ read U → T ≋ U
complete {Γ} T U p = ctx-trans (sound T)
  (ctx-trans (subst (normal T ≋_) (cong (emit Γ) p) (ctx-refl (normal T))) (ctx-sym (sound U)))

conversion : (T U : Tel Γ) → Dec (T ≋ U)
conversion {Γ} T U with discrete Γ (read T) (read U)
... | yes p = yes (complete T U p)
... | no k = no (λ w → k (invariant w))

presented : (Tel Γ Q./ _≋_) ≃ Normal Γ
presented {Γ} = isoToEquiv (iso
  (Q.rec (Discrete→isSet (discrete Γ)) read (λ T U → invariant))
  (λ n → Q.[ emit Γ n ]) (stable Γ)
  (Q.elimProp (λ z → Q.squash/ _ z) (λ T → sym (Q.eq/ T _ (sound T)))))

-- Normalize the annotation under the current binder, then move its
-- derivation to the context containing the normalized domain. This also
-- handles a reply key that reads an earlier variable of function type.
form : Valid T → Form T A → Form T (C.normal A)
form V nameF = nameF
form V (replyF k) = replyF (R.readback V k)
form {T = T} V (piF {A = A} p q) = piF (form V p)
  (retelescopeForm (snocV V p) (same-snoc (ctx-refl T) (C.sound A)) (form (snocV V p) q))
form {T = T} V (sigmaF {A = A} p q) = sigmaF (form V p)
  (retelescopeForm (snocV V p) (same-snoc (ctx-refl T) (C.sound A)) (form (snocV V p) q))

formation : Valid T → Form T A → Form (normal T) (C.normal A)
formation {T = T} V p = retelescopeForm V (sound T) (form V p)

valid : Valid T → Valid (normal T)
valid rootV = rootV
valid (snocV V p) = snocV (valid V) (formation V p)

-- The normal program, the normal reply family, and every normal binder
-- now carry source derivations. The map back to the authored cut is explicit.
program : ∀ {t : L.Term Γ a} {T : Tel Γ} {A : Ty Γ a} →
  Valid T → Has T A t → Has (normal T) (C.normal A) (L.embed (L.nf t))
program {T = T} {A} V d = retelescopeHas V (sound T)
  (conv (C.sound A) (form V (S.formation V d)) (R.readback V d))
