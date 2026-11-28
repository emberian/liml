{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeCaptureSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import PureLambdaSyntax as L
import GenerativeAnnotation as N
import GenerativeAnnotatedScope as C
import GenerativeEmbedding
import GenerativeRequestSlice as S
import GenerativeSliceDescent using (closed-join)
import GenerativeSupportMask as M
import GenerativeSupportOverlap as O
import GenerativeSupportTerms as Short
import GenerativeSubscopeChart as Route
open import GenerativeSupportClosure using (Closed)
import GenerativeWorldSquare as SQ

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Sem = GenerativeEmbedding.Model Key Ticket Answers using (El; EnvLine; worlds; module D; module I)
  module D = Sem.D using (Env; Val; renEnv)
  module I = Sem.I using (World; env)
  private module Wire = Route.Model Key Ticket Answers using (module Compare)

  cut : ∀ {Γ} (s : C.ScopeCode Γ) (m : M.Mask Γ) → Closed s m → Type ℓ
  cut s m h = I.World (Sem.worlds (C.scope (S.Scope.code (S.restrict s m h))))

  env : ∀ {Γ} (s : C.ScopeCode Γ) (m : M.Mask Γ) (h : Closed s m) → cut s m h → D.Env (M.select m)
  env s m h = I.env (Sem.worlds (C.scope (S.Scope.code (S.restrict s m h))))

  -- Four explicit ancestry tracks allow another declaration to read the
  -- preceding cut before it pays for its own value and warrant.
  module At {Γ} (s : C.ScopeCode Γ) (m n : M.Mask Γ) (h : Closed s m) (k : Closed s n) where
    all = M.join m n
    shared = O.meet m n
    ok-all = GenerativeSliceDescent.closed-join s m n h k
    ok-shared = O.closed-meet s m n h k
    U = cut s all ok-all
    W = cut s m h
    E = cut s n k
    C′ = cut s shared ok-shared
    ru : U → D.Env (M.select all)
    ru = env s all ok-all
    rw : W → D.Env (M.select m)
    rw = env s m h
    re : E → D.Env (M.select n)
    re = env s n k
    rc : C′ → D.Env (M.select shared)
    rc = env s shared ok-shared

    record Chart : Type ℓ where
      constructor chart
      field
        square : SQ.Square U W E C′
        uw : (u : U) → Sem.EnvLine (D.renEnv (Route.to-join-left m n) (ru u)) (rw (SQ.west square u))
        ue : (u : U) → Sem.EnvLine (D.renEnv (Route.to-join-right m n) (ru u)) (re (SQ.east square u))
        wc : (w : W) → Sem.EnvLine (D.renEnv (Route.from-meet-left m n) (rw w)) (rc (SQ.left square w))
        ec : (e : E) → Sem.EnvLine (D.renEnv (Route.from-meet-right m n) (re e)) (rc (SQ.right square e))

  -- Read exactly the same annotation at both endpoints of a subscope.
  -- The value itself is fixed; only its evidence changes charts.
  module Field {Γ a} (B : N.FormCode Γ a) where
    Fee : (m : M.Mask Γ) (h : M.usedF B M.⊆ m) → D.Env (M.select m) → D.Val a → Type ℓ
    Fee m h = Sem.El (N.family (fst (Short.scopeF m B h)))

    change : (m n : M.Mask Γ) (p : m M.⊆ n) (x : M.usedF B M.⊆ m) (y : M.usedF B M.⊆ n)
      (δ : D.Env (M.select n)) (η : D.Env (M.select m)) (line : Sem.EnvLine (D.renEnv (Route.embed m n p) δ) η)
      (v : D.Val a) → Fee n y δ v ≃ Fee m x η v
    change m n p x y δ η line v = pathToEquiv (Wire.Compare.warrant m n p B x y δ η line v)
