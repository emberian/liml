{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotatedScope where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeContext as X
import GenerativeTelescopeReadback as R
import GenerativeTelescopeSubstitution as S
import GenerativeAnnotation as N
import GenerativeAnnotationCheck as C
import GenerativeAnnotationQuotation as Q

private variable
  Γ Δ : L.Ctx
  a : L.Ty

-- A cold image carries the declaration in its own predecessor scope.
-- No declaration, typing derivation, substitution, or host cut is implicit
-- in the receiver's initial state.
data ScopeCode : L.Ctx → Type where
  rootC : ScopeCode L.∅
  snocC : ScopeCode Γ → N.FormCode Γ a → ScopeCode (Γ L.▻ a)

scope : ScopeCode Γ → G.Tel Γ
scope rootC = G.root
scope (snocC s c) = G.snoc (scope s) (N.family c)

Well : ScopeCode Γ → Type
Well rootC = Unit
Well (snocC s c) = Well s × N.OkayF (scope s) c

valid : (s : ScopeCode Γ) → Well s → G.Valid (scope s)
valid rootC _ = G.rootV
valid (snocC s c) (w , f) = G.snocV v (C.formation v c f)
  where v = valid s w

checkScope : (s : ScopeCode Γ) → Dec (Well s)
checkScope rootC = yes tt
checkScope (snocC s c) with checkScope s
... | no bad = no (λ w → bad (fst w))
... | yes h with C.checkForm (valid s h) c
...   | no bad = no (λ w → bad (snd w))
...   | yes f = yes (h , f)

record ScopeImage (T : G.Tel Γ) : Type where
  constructor declared
  field
    code : ScopeCode Γ
    ancestry : scope code ≡ T
    checked : Well code

quoteScope : {T : G.Tel Γ} → G.Valid T → ScopeImage T
quoteScope G.rootV = declared rootC refl tt
quoteScope (G.snocV V F) with quoteScope V | Q.quoteF F
... | declared s p w | Q.formed c q f = declared (snocC s c) (cong₂ G.snoc p q)
  (w , subst (λ T → N.OkayF T c) (sym p) f)

-- The erased arity and context are data inside a complete image. They
-- make scoped codes first-order even when an archive changes arity.
record Program : Type where
  constructor program
  field
    spine : L.Ctx
    arity : L.Ty
    declarations : ScopeCode spine
    body : N.ExprCode spine arity
open Program public

Admitted : Program → Type
Admitted (program _ _ s e) = Well s × N.Okay (scope s) e

admit : (p : Program) → Dec (Admitted p)
admit (program _ _ s e) with checkScope s
... | no bad = no (λ q → bad (fst q))
... | yes h with C.check (valid s h) e
...   | no bad = no (λ q → bad (snd q))
...   | yes f = yes (h , f)

result : (p : Program) → G.Ty (spine p) (arity p)
result (program _ _ s e) = N.inferred (scope s) e

recover : (p : Program) → Admitted p →
  G.Has (scope (declarations p)) (result p) (N.term (body p))
recover (program _ _ s e) (h , f) = C.typing (valid s h) e f

-- A different presentation of the same arity spine may redeclare its
-- dependent keys up to beta-eta. This test compares every prefix and
-- replays the source proof under the receiving declarations.
redeclare : (p : Program) (U : G.Tel (spine p)) →
  Dec (scope (declarations p) X.≋ U)
redeclare p = R.conversion (scope (declarations p))

recoverAs : (p : Program) (h : Admitted p) (U : G.Tel (spine p)) →
  scope (declarations p) X.≋ U → G.Has U (result p) (N.term (body p))
recoverAs p h U w = X.retelescopeHas (valid (declarations p) (fst h)) w (recover p h)

record ProgramImage {Γ : L.Ctx} {a : L.Ty} (T : G.Tel Γ)
                    (A : G.Ty Γ a) (t : L.Term Γ a) : Type where
  constructor packed
  field
    declarationsC : ScopeCode Γ
    bodyC : N.ExprCode Γ a
    ancestry : scope declarationsC ≡ T
    erases : N.term bodyC ≡ t
    principal : N.inferred (scope declarationsC) bodyC ≡ A
    checked : Admitted (program Γ a declarationsC bodyC)

-- The emitted source may contain reducible commands. Quotation preserves
-- the written syntax and the full telescope, including keys in dependent
-- declarations, before the receiver runs a normalization or a clock change.
pack : ∀ {T : G.Tel Γ} {A : G.Ty Γ a} {t} →
  G.Valid T → G.Has T A t → ProgramImage T A t
pack v d with quoteScope v | Q.quoteE d
... | declared s p w | Q.authored e q r h = packed s e p q
  (cong (λ T → N.inferred T e) p ∙ r) (w , subst (λ T → N.Okay T e) (sym p) h)

-- Arbitrary changes of scope explicitly supply one typed operand per old
-- handle. This substitutes in the dependent result as well as the program.
install : (p : Program) {U : G.Tel Δ} {σ : L.Sub (spine p) Δ} →
  Admitted p → S.SubFit (scope (declarations p)) U σ →
  G.Has U (G.subTy σ (result p)) (L.substT σ (N.term (body p)))
install p h fit = S.substituteHas fit (recover p h)
