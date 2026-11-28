{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeFamilyConversion where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no)
import PureLambdaNormal as L
import PureLambdaCompare as F
import PureLambdaEquations as E
import PureLambdaSoundness as S
import PureLambdaStability as St
open import GenerativeTelescope using (Ty; name; reply; pi; sigma; _≅_; eq-name; eq-reply; eq-pi; eq-sigma)

-- A simple arity already fixes the binding structure. The remaining
-- data in a canonical family are the normal keys at its reply leaves.
Code : L.Ctx → L.Ty → Type
Code Γ L.key = Unit
Code Γ L.ticket = L.Nf Γ L.key
Code Γ (a L.⇒ b) = Code Γ a × Code (Γ L.▻ a) b
Code Γ (a L.⊗ b) = Code Γ a × Code (Γ L.▻ a) b

private variable
  Γ : L.Ctx
  a : L.Ty

read : Ty Γ a → Code Γ a
read name = tt
read (reply k) = L.nf k
read (pi A B) = read A , read B
read (sigma A B) = read A , read B

emit : (a : L.Ty) → Code Γ a → Ty Γ a
emit L.key _ = name
emit L.ticket n = reply (L.embed n)
emit (a L.⇒ b) (A , B) = pi (emit a A) (emit b B)
emit (a L.⊗ b) (A , B) = sigma (emit a A) (emit b B)

stable : (a : L.Ty) (n : Code Γ a) → read (emit a n) ≡ n
stable L.key tt = refl
stable L.ticket n = St.normal-stable n
stable (a L.⇒ b) (A , B) i = stable a A i , stable b B i
stable (a L.⊗ b) (A , B) i = stable a A i , stable b B i

invariant : {A B : Ty Γ a} → A ≅ B → read A ≡ read B
invariant eq-name = refl
invariant (eq-reply e) = E.nf-invariant e
invariant (eq-pi e d) i = invariant e i , invariant d i
invariant (eq-sigma e d) i = invariant e i , invariant d i

complete : (A B : Ty Γ a) → read A ≡ read B → A ≅ B
complete name name _ = eq-name
complete (reply t) (reply u) eq = eq-reply (S.readback-complete t u eq)
complete (pi A B) (pi U V) eq = eq-pi (complete A U (cong fst eq)) (complete B V (cong snd eq))
complete (sigma A B) (sigma U V) eq = eq-sigma (complete A U (cong fst eq)) (complete B V (cong snd eq))

private
  product : ∀ {X Y : Type} → Discrete X → Discrete Y → Discrete (X × Y)
  product dx dy (a , b) (u , v) with dx a u
  ... | no reject = no λ p → reject (cong fst p)
  ... | yes l with dy b v
  ...   | no reject = no λ p → reject (cong snd p)
  ...   | yes r = yes (λ i → l i , r i)

discrete : (Γ : L.Ctx) (a : L.Ty) → Discrete (Code Γ a)
discrete Γ L.key tt tt = yes refl
discrete Γ L.ticket = F.nfDiscrete
discrete Γ (a L.⇒ b) = product (discrete Γ a) (discrete (Γ L.▻ a) b)
discrete Γ (a L.⊗ b) = product (discrete Γ a) (discrete (Γ L.▻ a) b)

conversion : (A B : Ty Γ a) → Dec (A ≅ B)
conversion {Γ} {a} A B with discrete Γ a (read A) (read B)
... | yes p = yes (complete A B p)
... | no reject = no λ e → reject (invariant e)
