{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentCellularInterchange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Transport using (transportComposite)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Bool using (Bool; true; false; not; notnot; true≢false)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentCellularSignature as Signature

module Src = Signature.Language Unit (λ _ _ → ⊥)
module L = Src.L
module S = Src.Model Unit (λ _ → ⊥) (λ x _ → x) (λ x → x) (λ _ _ ())
module B = Src.Base

-- The original signature admits two steps and no relation. The patch
-- states that following these two steps in either order has the same
-- outcome. Even these constant boundaries are submitted as scoped terms.
vertices = L.name L.empty
Γ = L.empty L.▻ vertices
loops = L.bool Γ
no-faces = L.reply (L.atom {Γ = Γ} tt)
one-face = L.name Γ

side : ∀ {a} → Bool → L.Tm (Γ L.▻ a) (L.pull loops L.weaken)
side b = L.inst (L.bit b) L.weaken

d : B.Declaration L.empty
d = B.present vertices loops no-faces (side true) (side true) (side false) (side false)

interchange : Src.Patch d
interchange = Src.faces one-face (side true) (side true) (side false) (side false)

module A = S.At (B.publish d) tt*
module Patch = A.Change Src.start interchange
module Rec = Patch.For (λ _ → Type)
module O = A.Over.Build tt Src.start

-- Four addresses suffice to distinguish the two orderings. One clock
-- complements the first bit. The other interchanges the two bit fields.
Address = Bool × Bool
flip-first : Address → Address
flip-first z = not (fst z) , snd z
undo-flip : (z : Address) → flip-first (flip-first z) ≡ z
undo-flip (a , b) i = notnot a i , b
flip-eq : Address ≃ Address
flip-eq = isoToEquiv (iso flip-first flip-first undo-flip undo-flip)

exchange : Address → Address
exchange z = snd z , fst z
exchange-eq : Address ≃ Address
exchange-eq = isoToEquiv (iso exchange exchange (λ _ → refl) (λ _ → refl))

p q : Address ≡ Address
p = ua flip-eq
q = ua exchange-eq

-- The saved handler is defined on every point and path in the original
-- signature. It takes values in the universe, so its steps record actual
-- transports of addresses.
saved : Rec.Saved
saved (_ , O.point) = Address
saved (_ , O.step (lift true) i) = p i
saved (_ , O.step (lift false) i) = q i
saved (_ , O.face () i j)

private
  read-order : (f g : Address ≃ Address) (v : Address) →
    transport (ua f ∙ ua g) v ≡ fst g (fst f v)
  read-order f g v = transportComposite (ua f) (ua g) v
    ∙ cong (transport (ua g)) (uaβ f v) ∙ uaβ g (fst f v)

  incompatible : Square p p q q → ⊥
  incompatible s = true≢false (cong fst
    (sym (read-order exchange-eq flip-eq (false , false))
      ∙ cong (λ path → transport path (false , false)) (Square→compPath s)
      ∙ read-order flip-eq exchange-eq (false , false)))

no-repair : Rec.Repairs saved → ⊥
no-repair evidence = incompatible (evidence tt tt)

no-continuation : fiber Rec.restrict saved → ⊥
no-continuation saved-again = no-repair (fst (Rec.obligations saved) saved-again)

-- Both signatures individually install in the resident. The failure
-- concerns continuing *this particular higher policy* across the new law.
module Installed = S.Installed {Δ = L.empty} tt*
before after : Src.Code L.empty
before = B.publish d , Src.start
after = B.publish d , Src.attach Src.start interchange

before-reply : S.Fiber before tt*
before-reply = tt , O.point

after-reply : S.Fiber after tt*
after-reply = Patch.include before-reply

receives-grown-image : lower (Installed.R.M.result Installed.R.fetch (Installed.R.load (Installed.name before))
  (Installed.run (Installed.name before) after after-reply)) ≡ after-reply
receives-grown-image = refl
