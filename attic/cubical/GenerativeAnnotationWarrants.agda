{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeAnnotationWarrants where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeTelescopeSubstitution as S
import GenerativeNormalInversion as Inv
import GenerativeAnnotation as N
import GenerativeAnnotationCheck as C
import GenerativeConversionCoherence
import GenerativeWarrants

-- The two checkers may choose different conversions at each annotation
-- and different proofs of validity for their shared receiving scope.
-- Fixing the run's variable warrants fixes the warrant they compute.
module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module W = GenerativeWarrants.Model Key Ticket Answers
  module B = W.B
  module D = B.D
  module Eq = GenerativeConversionCoherence.Model Key Ticket Answers

  private variable
    Γ : L.Ctx
    a b : L.Ty
    T : G.Tel Γ

  Agree : {T : G.Tel Γ} {A : G.Ty Γ a} {t : L.Term Γ a} →
    G.Has T A t → G.Has T A t → Type ℓ
  Agree {T = T} h k = (ρ : D.Env _) (η : W.WEnv T ρ) → W.evalW h ρ η ≡ W.evalW k ρ η

  private
    convert : ∀ {A B : G.Ty Γ a} {t : L.Term Γ a}
      (e f : A G.≅ B) {F H : G.Form T B} {x y : G.Has T A t} →
      Agree x y → Agree (G.conv e F x) (G.conv f H y)
    convert {t = t} e f same ρ η i =
      transport (Eq.agrees e f ρ (D.eval t ρ) i) (same ρ η i)

    apply : (P : G.Ty Γ (a L.⇒ b)) (V X : G.Valid T) {t : L.Term Γ (a L.⇒ b)} {x : L.Term Γ a}
      {h k : G.Has T P t} {l r : G.Has T (Inv.dom P) x} → Agree h k → Agree l r →
      Agree (Inv.eliminate P V h l) (Inv.eliminate P X k r)
    apply (G.pi A F) V X {t} {x} {h} {k} same args with S.formation V h | S.formation X k
    ... | G.piF _ _ | G.piF _ _ = λ ρ η i →
      transport (sym (W.atLine F x ρ (D.eval t ρ (D.eval x ρ))))
        (same ρ η i (D.eval x ρ) (args ρ η i))

    first : (P : G.Ty Γ (a L.⊗ b)) (V X : G.Valid T) {t : L.Term Γ (a L.⊗ b)}
      {h k : G.Has T P t} → Agree h k →
      Agree (Inv.project-left P V h) (Inv.project-left P X k)
    first (G.sigma A F) V X {h = h} {k} same with S.formation V h | S.formation X k
    ... | G.sigmaF _ _ | G.sigmaF _ _ = λ ρ η i → fst (same ρ η i)

    second : (P : G.Ty Γ (a L.⊗ b)) (V X : G.Valid T) {t : L.Term Γ (a L.⊗ b)}
      {h k : G.Has T P t} → Agree h k →
      Agree (Inv.project-right P V h) (Inv.project-right P X k)
    second (G.sigma A F) V X {t} {h} {k} same with S.formation V h | S.formation X k
    ... | G.sigmaF _ _ | G.sigmaF _ _ = λ ρ η i →
      transport (sym (W.atLine F (L.firstT t) ρ (snd (D.eval t ρ)))) (snd (same ρ η i))

  receipts : (e : N.ExprCode Γ a) (V X : G.Valid T) (h k : N.Okay T e) →
    Agree (C.typing V e h) (C.typing X e k)
  receipts (N.varC v) V X h k ρ η = refl
  receipts (N.lamC A e) V X (F , h) (H , k) ρ η i x w =
    receipts e (G.snocV V (C.formation V A F)) (G.snocV X (C.formation X A H)) h k
      (D.extend ρ x) (W.extendW η w) i
  receipts {T = T} (N.appC f x) V X (h , l , u) (k , r , v) =
    apply (N.inferred T f) V X (receipts f V X h k)
      (convert u v {F = Inv.function-form (S.formation V (C.typing V f h))}
        {H = Inv.function-form (S.formation X (C.typing X f k))}
        {x = C.typing V x l} {y = C.typing X x r} (receipts x V X l r))
  receipts (N.pairC B x y) V X (l , F , h , u) (r , H , k , v) ρ η i =
    receipts x V X l r ρ η i ,
    transport (W.atLine (N.family B) (N.term x) ρ (D.eval (N.term y) ρ))
      (transport (Eq.agrees u v ρ (D.eval (N.term y) ρ) i) (receipts y V X h k ρ η i))
  receipts {T = T} (N.firstC p) V X h k =
    first (N.inferred T p) V X (receipts p V X h k)
  receipts {T = T} (N.secondC p) V X h k =
    second (N.inferred T p) V X (receipts p V X h k)
  receipts (N.asC e A) V X (h , F , u) (k , H , v) =
    convert u v {F = C.formation V A F} {H = C.formation X A H}
      {x = C.typing V e h} {y = C.typing X e k} (receipts e V X h k)

  expected : (e : N.ExprCode Γ a) (V X : G.Valid T) {A : G.Ty Γ a}
    (F H : G.Form T A) (u v : N.Okay T e × (N.inferred T e G.≅ A)) →
    Agree (C.expected V F e u) (C.expected X H e v)
  expected e V X F H (h , p) (k , q) = convert p q {F = F} {H = H}
    {x = C.typing V e h} {y = C.typing X e k} (receipts e V X h k)

  -- The archived world already contains the evidence for its bound
  -- variables. Rereading those variables survives a new validity proof
  -- even at a binder that was declared by a computed key.
  same-variables : {T : G.Tel Γ} (V X : G.Valid T) (γ : W.I.World (B.worlds T)) →
    Path (W.WEnv T (W.I.env (B.worlds T) γ))
      (W.read-vars {s = T} (B.variables V) γ) (W.read-vars {s = T} (B.variables X) γ)
  same-variables G.rootV G.rootV γ = refl
  same-variables (G.snocV {T = s} {A} V F) (G.snocV X H) (γ , x , w) =
    W.read-enter {s = s} {A} (B.variables V) (B.formed (B.variables V) F) γ x w
    ∙ (λ i v → W.extendW {s = s} {A} {W.I.env (B.worlds s) γ} {x} (same-variables V X γ i) w v)
    ∙ sym (W.read-enter {s = s} {A} (B.variables X) (B.formed (B.variables X) H) γ x w)

  at-world : {A : G.Ty Γ a} {t : L.Term Γ a} {h k : G.Has T A t}
    (V X : G.Valid T) → Agree h k → (γ : W.I.World (B.worlds T)) →
    fst (B.authored V h) γ ≡ fst (B.authored X k) γ
  at-world {T = T} {h = h} {k} V X same γ = W.read-term h (B.variables V) γ
    ∙ same (W.I.env (B.worlds T) γ) (W.read-vars {s = T} (B.variables V) γ)
    ∙ (λ i → W.evalW k (W.I.env (B.worlds T) γ) (same-variables V X γ i))
    ∙ sym (W.read-term k (B.variables X) γ)
