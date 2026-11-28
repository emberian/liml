{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativePaidCutSquare where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (invEq)
import PureLambdaNormal as L
import GenerativeTelescope as S
import GenerativeWarrantInterpretation
import GenerativeWarrants
import GenerativeEmbedding
import DependentInterface
import PureLambdaDenotation
import GenerativeCutRealization

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  private module M = GenerativeWarrantInterpretation.Model Key Ticket Answers using (Carries)
  private module W = GenerativeWarrants.Model Key Ticket Answers using (WEnv; evalW; read-term; read-vars)
  private module B = GenerativeEmbedding.Model Key Ticket Answers using (El; variables; worlds)
  private module Iw = DependentInterface.Model Key Ticket using (env)
  private module D = PureLambdaDenotation.Model Key Ticket using (Env; eval; sound)
  private module X = GenerativeCutRealization.Model Key Ticket Answers using (Due; pay; run)

  Receipt : ∀ {Γ} → S.Tel Γ → Type ℓ
  Receipt {Γ} s = Σ (D.Env Γ) (W.WEnv s)

  observe : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t} → S.Has s A t →
    (c : Receipt s) → B.El A (fst c) (D.eval t (fst c))
  observe h (ρ , η) = W.evalW h ρ η

  -- The input route is the actual path supplied for the cut. It can
  -- change the dictionary, including over a loop of erased environments.
  route : ∀ {Γ} {s : S.Tel Γ} {ρ δ : D.Env Γ} (p : Path (D.Env Γ) ρ δ) (η : W.WEnv s ρ) →
    Path (Receipt s) (ρ , η) (δ , subst (W.WEnv s) p η)
  route {s = s} p η i = p i , subst-filler (W.WEnv s) p η i

  across : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u : L.Term Γ a}
    {d : S.Has s A t} {h : S.Has s A u} {e : t L.≈ u} →
    (written : M.Carries e d h) → {c c′ : Receipt s} → (p : c ≡ c′) →
    SquareP (λ i j → B.El A (fst (p i)) (D.sound e (fst (p i)) j))
      (written (fst c) (snd c)) (written (fst c′) (snd c′))
      (λ i → observe d (p i)) (λ i → observe h (p i))
  across written p i j = written (fst (p i)) (snd (p i)) j

  -- Running a paid telescope uses its selected world and the path from
  -- that world to the receiving cut. Carry the whole horizontal proof
  -- along this same path so that its endpoints are exactly X.run.
  paid : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u : L.Term Γ a}
    (V : S.Valid s) {d : S.Has s A t} {h : S.Has s A u} {e : t L.≈ u} →
    M.Carries e d h → (δ : D.Env Γ) (due : X.Due s δ) →
    PathP (λ j → B.El A δ (D.sound e δ j)) (X.run V d δ due) (X.run V h δ due)
  paid {s = s} {A} V {d} {h} {e} written δ due j =
    transport (λ i → B.El A (p i) (D.sound e (p i) j)) (before j)
    where
    selected = invEq (X.pay s δ) due
    w = fst selected
    p : Path (D.Env _) (Iw.env (B.worlds s) w) δ
    p = snd selected
    ν = B.variables V
    before = W.read-term d ν w ◁ written (p i0) (W.read-vars ν w) ▷ sym (W.read-term h ν w)

  -- Paths of paid cuts need no common world representative. Each side
  -- runs the ordinary receiver and evaluates its own selected route.
  paid-square : ∀ {Γ a} {s : S.Tel Γ} {A : S.Ty Γ a} {t u : L.Term Γ a}
    (V : S.Valid s) {d : S.Has s A t} {h : S.Has s A u} {e : t L.≈ u}
    (written : M.Carries e d h) {old new : Σ (D.Env Γ) (X.Due s)} (p : old ≡ new) →
    SquareP (λ i j → B.El A (fst (p i)) (D.sound e (fst (p i)) j))
      (paid V {d = d} {h = h} {e = e} written (fst old) (snd old))
      (paid V {d = d} {h = h} {e = e} written (fst new) (snd new))
      (λ i → X.run V d (fst (p i)) (snd (p i)))
      (λ i → X.run V h (fst (p i)) (snd (p i)))
  paid-square V {d = d} {h = h} {e = e} written p i j = paid V {d = d} {h = h} {e = e} written (fst (p i)) (snd (p i)) j
