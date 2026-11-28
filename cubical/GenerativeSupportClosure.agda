{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeSupportClosure where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (true; false)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (rec)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeAnnotatedScope as S
open import GenerativeSupportMask

private variable Γ : L.Ctx

-- A retained declaration is checked in its own prefix. Keeping its slot
-- therefore also keeps every slot read by its complete type annotation.
Closed : S.ScopeCode Γ → Mask Γ → Type
Closed S.rootC nil = Unit
Closed (S.snocC s F) (mark m false) = Closed s m
Closed (S.snocC s F) (mark m true) = Closed s m × (usedF F ⊆ m)

close : S.ScopeCode Γ → Mask Γ → Mask Γ
close S.rootC nil = nil
close (S.snocC s F) (mark m false) = mark (close s m) false
close (S.snocC s F) (mark m true) = mark (close s (join m (usedF F))) true

covers : (s : S.ScopeCode Γ) (m : Mask Γ) → m ⊆ close s m
covers S.rootC nil = tt
covers (S.snocC s F) (mark m false) = covers s m , tt
covers (S.snocC s F) (mark m true) =
  trans m j (close s j) (left m (usedF F)) (covers s j) , tt
  where j = join m (usedF F)

closed : (s : S.ScopeCode Γ) (m : Mask Γ) → Closed s (close s m)
closed S.rootC nil = tt
closed (S.snocC s F) (mark m false) = closed s m
closed (S.snocC s F) (mark m true) = closed s j ,
  trans (usedF F) j (close s j) (right m (usedF F)) (covers s j)
  where j = join m (usedF F)

minimal : (s : S.ScopeCode Γ) (m n : Mask Γ) → m ⊆ n → Closed s n → close s m ⊆ n
minimal S.rootC nil nil _ _ = tt
minimal (S.snocC s F) (mark m false) (mark n false) (h , _) c = minimal s m n h c , tt
minimal (S.snocC s F) (mark m false) (mark n true) (h , _) (c , _) = minimal s m n h c , tt
minimal (S.snocC s F) (mark m true) (mark n false) (_ , bad) _ = rec bad
minimal (S.snocC s F) (mark m true) (mark n true) (h , _) (c , q) =
  minimal s (join m (usedF F)) n (merge m (usedF F) n h q) c , tt
