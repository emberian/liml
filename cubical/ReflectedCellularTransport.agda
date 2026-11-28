{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedCellularTransport where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; fiber)
import ReflectedTermTransport
import ReflectedCellularSignature
import InteractionFoliationRecovery

module Language {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module S = ReflectedCellularSignature.Language Atom Edge
  module L = S.L
  open ReflectedTermTransport.Language Atom Edge using (cast; cast-filler)

  -- A scoped operation reads the current parameter telescope plus a fresh
  -- argument. Substituting that argument requires a genuine type conversion
  -- in the reflected calculus. Both sides have the same semantic fiber.
  Operation : ∀ {Γ} → L.Ty Γ → L.Ty Γ → Type ℓ
  Operation {Γ} a b = L.Tm (Γ L.▻ a) (L.pull b L.weaken)

  apply : ∀ {Γ Δ a b} → Operation {Γ} a b → (σ : L.Sub Δ Γ) →
    L.Tm Δ (L.pull a σ) → L.Tm Δ (L.pull b σ)
  apply {Δ = Δ} {a} {b} f σ v = cast (L.project-type b {binder = a} σ v) (L.inst f (L.extend-sub σ v))

  record Frame : Type ℓ where
    constructor frame
    field
      parameters : L.Con
      decl : S.Declaration parameters
    vertices = parameters L.▻ S.vertices decl
    steps = S.steps decl
    faces = S.faces decl
    face-cut = vertices L.▻ faces
  open Frame public

  -- A transfer may choose new ambient parameters *and* a new vertex from
  -- the old vertex. Each new generator/face can also depend on the label.
  record Labels (s t : Frame) : Type ℓ where
    constructor labels
    field
      cut : L.Sub (vertices s) (vertices t)
      on-step : Operation (steps s) (L.pull (steps t) cut)
      on-face : Operation (faces s) (L.pull (faces t) cut)
    face-cut-map : L.Sub (face-cut s) (vertices t)
    face-cut-map = L.comp cut L.weaken

    -- Both presentations of a boundary now have the *same written type*.
    -- This lets the four compatibility proofs be resident identity terms.
    SideType = L.pull (L.pull (steps t) cut) L.weaken

    old-side : S.Boundary (decl s) → L.Tm (face-cut s) SideType
    old-side side = apply on-step L.weaken side

    new-face : L.Tm (face-cut s) (L.pull (faces t) face-cut-map)
    new-face = cast (L.ty-comp (faces t) cut L.weaken) on-face

    new-side : S.Boundary (decl t) → L.Tm (face-cut s) SideType
    new-side side = cast (sym (L.ty-comp (steps t) cut L.weaken))
      (apply side face-cut-map new-face)

    abstract
      Match : S.Boundary (decl s) → S.Boundary (decl t) → Type ℓ
      Match a b = L.Tm (face-cut s) (L.idT SideType (old-side a) (new-side b))

      certify : ∀ a b → L.Tm (face-cut s) (L.idT SideType (old-side a) (new-side b)) → Match a b
      certify a b witness = witness

      proof : ∀ a b → Match a b → L.Tm (face-cut s) (L.idT SideType (old-side a) (new-side b))
      proof a b witness = witness

      check-certificate : ∀ a b w → proof a b (certify a b w) ≡ w
      check-certificate a b w = refl
  open Labels public

  record Transfer (s t : Frame) : Type ℓ where
    constructor carry
    field
      operations : Labels s t
    private a = decl s
    private b = decl t
    field
      south : Match operations (S.south a) (S.south b)
      north : Match operations (S.north a) (S.north b)
      west : Match operations (S.west a) (S.west b)
      east : Match operations (S.east a) (S.east b)
  open Transfer public

  data Program : Frame → Frame → Type ℓ where
    stay : ∀ {s} → Program s s
    run : ∀ {s t} → Transfer s t → Program s t
    then : ∀ {s t u} → Program s t → Program t u → Program s u

  module Model {m} (X : Type m) (F : X → Type m) (policy : X → X → X)
    (point : Atom → X) (edge : ∀ a b → Edge a b → point a ≡ point b) where
    module R = S.Model X F policy point edge
    module M = R.M

    -- Evaluating a transport term over a type equality whose interpretation
    -- is constant recovers the original value. The filler keeps that path.
    application : ∀ {Γ Δ a b} (f : Operation {Γ} a b) (σ : L.Sub Δ Γ)
      (v : L.Tm Δ (L.pull a σ)) (δ : M.Env Δ) →
      M.val (apply f σ v) δ ≡ M.val f (M.env σ δ , M.val v δ)
    application {Δ = Δ} {b = b} f σ v δ i =
      M.val (cast-filler (L.project-type b σ v) (L.inst f (L.extend-sub σ v)) (~ i)) δ

    Total : Frame → Type m
    Total s = Σ[ γ ∈ M.Env (parameters s) ] R.At.Total (S.publish (decl s)) γ

    module Carry {s t : Frame} (b : Transfer s t) (γ : M.Env (parameters s))
      (v : M.El (S.vertices (decl s)) γ) where
      private
        l = operations b
        c = cut l
        ξ : M.Env (vertices s)
        ξ = γ , v
        η : M.Env (vertices t)
        η = M.env c ξ
      module From = R.At.Fiber (S.publish (decl s)) γ v
      module To = R.At.Fiber (S.publish (decl t)) (fst η) (snd η)

      step-map : From.Step → To.Step
      step-map a = M.val (on-step l) (ξ , a)

      face-map : From.Face → To.Face
      face-map r = M.val (on-face l) (ξ , r)

      private
        matches : (a : S.Boundary (decl s)) (d : S.Boundary (decl t)) → Match l a d →
          (r : From.Face) → step-map (From.side a r) ≡ To.side d (face-map r)
        matches a d w r =
          sym (application (on-step l) L.weaken a δ) ∙ M.val (proof l a d w) δ
          ∙ remove-cast ∙ application d (face-cut-map l) (new-face l) δ
          ∙ cong (λ h → M.val d (η , h)) face-value
          where
          δ : M.Env (face-cut s)
          δ = ξ , r
          remove-cast : M.val (new-side l d) δ ≡ M.val (apply d (face-cut-map l) (new-face l)) δ
          remove-cast i = M.val (cast-filler (sym (L.ty-comp (steps t) c L.weaken))
            (apply d (face-cut-map l) (new-face l)) (~ i)) δ
          face-value : M.val (new-face l) δ ≡ face-map r
          face-value i = M.val (cast-filler (L.ty-comp (faces t) c L.weaken)
            (on-face l) (~ i)) δ

      square : (r : From.Face) →
        Square (To.step (step-map (From.side (S.south (decl s)) r)))
               (To.step (step-map (From.side (S.north (decl s)) r)))
               (To.step (step-map (From.side (S.west (decl s)) r)))
               (To.step (step-map (From.side (S.east (decl s)) r)))
      square r = transport (λ i →
        Square (To.step (matches (S.south (decl s)) (S.south (decl t)) (south b) r (~ i)))
               (To.step (matches (S.north (decl s)) (S.north (decl t)) (north b) r (~ i)))
               (To.step (matches (S.west (decl s)) (S.west (decl t)) (west b) r (~ i)))
               (To.step (matches (S.east (decl s)) (S.east (decl t)) (east b) r (~ i))))
        (To.face (face-map r))

      map : From.Space → To.Space
      map From.point = To.point
      map (From.step g i) = To.step (step-map g) i
      map (From.face r i j) = square r i j

    execute : ∀ {s t} → Program s t → Total s → Total t
    execute stay z = z
    execute {s} {t} (run b) (γ , v , w) =
      fst η , snd η , Carry.map b γ v w
      where
      η : M.Env (vertices t)
      η = M.env (cut (operations b)) (γ , v)
    execute (then f g) z = execute g (execute f z)

    -- An authored transport induces a restriction on all policies,
    -- including those depending on the chosen vertex, path, or square.
    module Residual {p s t} (f : Program s t) (P : Total t → Type p) where
      module E = InteractionFoliationRecovery.Along (execute f) P (λ z → P (execute f z)) (λ _ h → h)
      open E public using (restrict; Payment; exact; fresh)
