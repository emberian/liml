{-# OPTIONS --cubical --safe --guardedness #-}
module HandlerReconstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; fiber; equivΠ; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Path using (PathP≡Path⁻)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
import ResidentProtocol as RP
import ResidentHandler as RH

private
  module Split {a b e f : Level} {A : Type a} {B : Type b}
    {E : A → Type e} {F : B → Type f} (key : A → B) (tail : (x : A) → E x → F (key x)) where

    total : Σ A E → Σ B F
    total (x , z) = key x , tail x z

    module At (v : B) (σ : F v) where
      Pieces : Type _
      Pieces = Σ[ x ∈ A ] Σ[ q ∈ key x ≡ v ] Σ[ z ∈ E x ]
                 PathP (λ i → F (q i)) (tail x z) σ

      split : fiber total (v , σ) ≃
        (Σ[ x ∈ A ] Σ[ q ∈ key x ≡ v ] fiber (tail x) (subst F (sym q) σ))
      split = rearrange ∙ₑ Σ-cong-equiv-snd (λ x → Σ-cong-equiv-snd (λ q → Σ-cong-equiv-snd
        (λ z → pathToEquiv (PathP≡Path⁻ (λ i → F (q i)) (tail x z) σ))))
        where
        rearrange : fiber total (v , σ) ≃ Pieces
        rearrange = isoToEquiv (iso
          (λ { ((x , z) , t) → x , (λ i → t i .fst) , z , (λ i → t i .snd) })
          (λ { (x , q , z , p) → (x , z) , (λ i → q i , p i) })
          (λ _ → refl) (λ _ → refl))

module Between {w c r v d u e : Level} (S : RP.Signature w c r) (T : RP.Signature v d u)
               (H : RH.Between.Handler S T e) where
  private module L = RP.Protocol S
  private module R = RP.Protocol T
  open RH.Between.Using S T H using (State; interpret; run; Output)

  -- Each entry is the *complete target interaction* that produced one
  -- source answer. The state returned by that interaction selects how the
  -- next source operation will be implemented.
  Steps : ∀ {a x y} {A : L.World → Type a} → L.Program A x → State x y → Type u
  Steps (L.ret _) h = Unit*
  Steps (L.call o f) h = Σ[ γ ∈ R.Play (interpret h o) ]
    Steps (f (R.value (interpret h o) γ .fst)) (R.value (interpret h o) γ .snd)

  group : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) →
    R.Play (run p h) ≃ Steps p h
  group (L.ret _) h = idEquiv _
  group (L.call o f) h = R.sequence-equiv _ (interpret h o) ∙ₑ
    Σ-cong-equiv-snd (λ γ → group (f (R.value (interpret h o) γ .fst)) (R.value (interpret h o) γ .snd))

  history : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) →
    Steps p h → L.Play p
  history (L.ret _) h _ = tt*
  history (L.call o f) h (γ , δ) = ans .fst , history (f (ans .fst)) (ans .snd) δ
    where ans = R.value (interpret h o) γ

  decode : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) →
    R.Play (run p h) → L.Play p
  decode p h γ = history p h (group p h .fst γ)

  -- For this particular archived play, choose an inner conversation and a
  -- path identifying its answer at EACH step. Reindex the remaining play
  -- along that very path to run it with the state the interpreter returned.
  Repairs : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) → State x y →
    L.Play p → Type (ℓ-max u r)
  Repairs (L.ret _) h _ = Unit*
  Repairs (L.call o f) h (v , σ) =
    Σ[ γ ∈ R.Play (interpret h o) ]
    Σ[ q ∈ R.value (interpret h o) γ .fst ≡ v ]
      Repairs (f (R.value (interpret h o) γ .fst)) (R.value (interpret h o) γ .snd)
              (subst (λ v′ → L.Play (f v′)) (sym q) σ)

  private
    fixed : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y)
      (ρ : L.Play p) → fiber (history p h) ρ ≃ Repairs p h ρ
    fixed (L.ret _) h _ = isoToEquiv (iso (λ _ → tt*) (λ _ → tt* , refl) (λ _ → refl) (λ _ → refl))
    fixed (L.call o f) h (v , σ) = Split.At.split
      (λ γ → R.value (interpret h o) γ .fst)
      (λ γ → history (f (R.value (interpret h o) γ .fst)) (R.value (interpret h o) γ .snd)) v σ
      ∙ₑ Σ-cong-equiv-snd λ γ → Σ-cong-equiv-snd λ q →
        fixed (f (R.value (interpret h o) γ .fst)) (R.value (interpret h o) γ .snd) _

  exact : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) (ρ : L.Play p) →
    fiber (decode p h) ρ ≃ Repairs p h ρ
  exact p h ρ = Σ-cong-equiv-fst {B = λ δ → history p h δ ≡ ρ} (group p h) ∙ₑ fixed p h ρ

  -- Equivalently keep the archived tail fixed and transport the new
  -- private state forward into the world where that tail expects to run.
  -- These two descriptions use opposite sides of the same lifting square.
  Regraft : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) → State x y →
    L.Play p → Type (ℓ-max u r)
  Regraft (L.ret _) h _ = Unit*
  Regraft {x = x} (L.call o f) h (v , σ) =
    Σ[ γ ∈ R.Play (interpret h o) ]
    Σ[ q ∈ R.value (interpret h o) γ .fst ≡ v ]
      Regraft (f v) (subst (λ a → State (L.next x o a) (R.end (interpret h o) γ)) q
                            (R.value (interpret h o) γ .snd)) σ

  regraft : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y)
    (ρ : L.Play p) → Repairs p h ρ ≃ Regraft p h ρ
  regraft (L.ret _) h _ = idEquiv _
  regraft {x = x} (L.call o f) h (v , σ) = Σ-cong-equiv-snd λ γ → Σ-cong-equiv-snd λ q →
    let response = R.value (interpret h o) γ
        at-cut = λ a → State (L.next x o a) (R.end (interpret h o) γ)
        station = subst-filler at-cut q (response .snd)
        remaining = subst-filler (λ a → L.Play (f a)) (sym q) σ
    in pathToEquiv (λ i → Repairs (f (q i)) (station i) (remaining (~ i)))
       ∙ₑ regraft (f v) (station i1) σ

  fixed-regraft : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y)
    (ρ : L.Play p) → fiber (decode p h) ρ ≃ Regraft p h ρ
  fixed-regraft p h ρ = exact p h ρ ∙ₑ regraft p h ρ

  -- Read back the actual target world and the station inhabited there.
  final : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) (δ : Steps p h)
    → Σ[ z ∈ R.World ] State (L.end p (history p h δ)) z
  final (L.ret _) h _ = _ , h
  final (L.call o f) h (γ , δ) = final (f (ans .fst)) (ans .snd) δ
    where ans = R.value (interpret h o) γ

  private
    outcome : ∀ {a y} {A : R.World → Type a} (p : R.Program A y) (γ : R.Play p) → Σ R.World A
    outcome p γ = R.end p γ , R.value p γ

    bind-split : ∀ {a b y} {A : R.World → Type a} {B : R.World → Type b}
      (t : R.Program A y) (k : (z : R.World) → A z → R.Program B z) (γ : R.Play (R.bind t k)) →
      let (δ , ε) = R.split-play k t γ in
      outcome (R.bind t k) γ ≡ outcome (k (R.end t δ) (R.value t δ)) ε
    bind-split (R.ret _) k γ = refl
    bind-split (R.call o f) k (v , γ) with R.split-play k (f v) γ | bind-split (f v) k γ
    ... | δ , ε | p = p

  verified-output : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y)
    (γ : R.Play (run p h)) → let
      δ = group p h .fst γ
      ρ = history p h δ
      here = final p h δ
    in outcome (run p h) γ ≡ (here .fst , L.end p ρ , here .snd , L.value p ρ)
  verified-output (L.ret _) h γ = refl
  verified-output (L.call o f) h γ with R.split-play k (interpret h o) γ | bind-split (interpret h o) k γ
    where k = λ z ab → run (f (ab .fst)) (ab .snd)
  ... | δ , ε | step = step ∙ verified-output (f (ans .fst)) (ans .snd) ε
    where ans = R.value (interpret h o) δ

  -- Every concrete trace is equivalent to a decoded source trace plus
  -- all the evidence that this particular interpreter can implement it.
  histories : ∀ {a x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y) →
    R.Play (run p h) ≃ Σ (L.Play p) (Repairs p h)
  histories p h = decompose ∙ₑ Σ-cong-equiv-snd (exact p h)
    where
    decompose : R.Play (run p h) ≃ (Σ[ ρ ∈ L.Play p ] fiber (decode p h) ρ)
    decompose = isoToEquiv (iso
      (λ γ → decode p h γ , γ , refl) (λ t → t .snd .fst)
      (λ { (ρ , γ , q) i → q i , γ , λ j → q (i ∧ j) })
      (λ _ → refl))

  module Claims {a b x y} {A : L.World → Type a} (p : L.Program A x) (h : State x y)
    (Q : L.Play p → Type b) where

    possible : R.Diamond (run p h) (λ γ → Q (decode p h γ)) ≃
      (Σ[ ρ ∈ L.Play p ] (Repairs p h ρ × Q ρ))
    possible = Σ-cong-equiv-fst {B = λ v → Q (v .fst)} (histories p h)
             ∙ₑ isoToEquiv (iso (λ { ((ρ , w) , q) → ρ , w , q })
                                (λ { (ρ , w , q) → (ρ , w) , q }) (λ _ → refl) (λ _ → refl))

    necessary : R.Box (run p h) (λ γ → Q (decode p h γ)) ≃
      ((ρ : L.Play p) → Repairs p h ρ → Q ρ)
    necessary = equivΠ {B = λ γ → Q (decode p h γ)} {B' = λ t → Q (t .fst)}
      (histories p h) (λ _ → idEquiv _)
      ∙ₑ isoToEquiv (iso (λ f ρ w → f (ρ , w)) (λ f t → f (t .fst) (t .snd))
                         (λ _ → refl) (λ _ → refl))
