{-# OPTIONS --cubical --safe --guardedness #-}
module ReflectedComprehensionBoundary where

open import Cubical.Foundations.Prelude hiding (Sub; comp; empty)
open import Cubical.Foundations.HLevels using (isSet→SquareP; isOfHLevelRetract; isOfHLevel)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
import Cubical.Data.Bool.Base as B
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Cubical.Data.Empty.Base using (⊥; ⊥*; rec*)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (0≢1-ℤ)
import Cubical.HITs.S1.Base as Circle
import ReflectedBooleanCompletion
import ReflectedPullObstruction as O

module For {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module C = ReflectedBooleanCompletion.Completion Atom Edge
  module S = C.S
  open S

  -- A type observer which extends through the actual coherent Boolean
  -- completion. Substitution changes the coordinate read by Σ, identity
  -- and code. Bool has constant colour even underneath an arbitrary trail.
  mark : ∀ {Γ} → Ty Γ → O.Coordinates → Bool
  mark (nameᶜ Γ) s = false
  mark (bool Γ) s = false
  mark (reply q) s = false
  mark (piT a b) s = false
  mark (sigmaT a b) s = fst s
  mark (idT a v w) s = fst s
  mark (codeT Δ a) s = fst s
  mark (pullᶜ a σ) s = mark a (C.O.action σ s)
  mark (ty-id a i) s = mark a s
  mark (ty-comp a σ τ i) s = mark a (C.O.action σ (C.O.action τ s))
  mark (pi-pull a b σ i) s = false
  mark (project-type a σ v i) s = mark a (C.O.action σ s)
  mark (reply-pull q σ i) s = false
  mark (name-pull σ i) s = false

  via : ∀ {Δ Ω} {f : Ty Δ → Ty Ω} → C.Trail f → O.Coordinates → O.Coordinates
  via C.here s = s
  via (C.pre σ w) s = C.O.action σ (via w s)

  marked : ∀ {Δ Ω} {f : Ty Δ → Ty Ω} (w : C.Trail f) (a : Ty Δ) (s : O.Coordinates) →
           mark (f a) s ≡ mark a (via w s)
  marked C.here a s = refl
  marked (C.pre σ w) a s = marked w (pull a σ) s

  observer : ∀ {Ω} → O.Coordinates → C.Diagram Ω Bool
  C.Diagram.point (observer s) a = mark a s
  C.Diagram.edge (observer s) w σ = marked w (pull (bool _) σ) s ∙ sym (marked w (bool _) s)
  C.Diagram.unit (observer s) w = isSetBool _ _ _ _
  C.Diagram.compose (observer s) w σ τ = isSet→SquareP (λ _ _ → isSetBool) _ _ _ _

  see : ∀ {Ω} → C.Completed Ω → Bool
  see = C.realize (observer (true , false))

  no-completed-sigma-pull : ∀ {Γ} (a c : Ty Γ) (b : Ty (Γ ▻ a)) →
    C.reindex (drop {a = c}) (C.old (sigmaT a b)) ≡
      C.old (sigmaT (pull a drop) (pull b (up drop a))) → ⊥
  no-completed-sigma-pull a c b p = false≢true (cong see p)

  no-completed-identity-pull : ∀ {Γ} (a c : Ty Γ) (u v : Tm Γ a) →
    C.reindex (drop {a = c}) (C.old (idT a u v)) ≡
      C.old (idT (pull a drop) (inst u drop) (inst v drop)) → ⊥
  no-completed-identity-pull a c u v p = false≢true (cong see p)

  no-completed-code-pull : ∀ {Γ Θ} (c : Ty Γ) (a : Ty Θ) →
    C.reindex (drop {a = c}) (C.old (codeT Θ a)) ≡ C.old (codeT Θ a) → ⊥
  no-completed-code-pull c a p = false≢true (cong see p)

  -- The raw substitution sort has category laws. Its two section
  -- constructors do not satisfy the split-comprehension equations there.
  -- Difference lists make the category laws compute for every argument.
  Word = List Bool

  trace : ∀ {Γ Δ} → Sub Γ Δ → Word → Word
  trace identᶜ xs = xs
  trace (compᶜ σ τ) xs = trace σ (trace τ xs)
  trace terminal xs = xs
  trace drop xs = xs
  trace drop-name xs = xs
  trace (lift-name σ) xs = xs
  trace (plug q) xs = xs
  trace (lift-sub σ a) xs = xs
  trace (single v) xs = true ∷ xs
  trace (pair-sub σ v) xs = false ∷ xs
  trace (sub-idˡ σ i) xs = trace σ xs
  trace (sub-idʳ σ i) xs = trace σ xs
  trace (sub-assoc σ τ υ i) xs = trace σ (trace τ (trace υ xs))

  private
    nonempty : Word → Bool
    nonempty [] = false
    nonempty (b ∷ xs) = true

  no-split : ∀ {Γ a} (t : Tm Γ a) → comp drop (single t) ≡ ident → ⊥
  no-split t p = false≢true (sym (cong (λ σ → nonempty (trace σ [])) p))

  letter : ∀ {Γ} → Bool → Sub Γ Γ
  letter true = comp drop (single (bit true))
  letter false = comp drop (extend-sub ident (inst (bit true) ident))

  letters : ∀ {Γ} → Word → Sub Γ Γ
  letters [] = ident
  letters (c ∷ cs) = comp (letter c) (letters cs)

  recover : ∀ {Γ} (cs : Word) → trace (letters {Γ} cs) [] ≡ cs
  recover [] = refl
  recover {Γ} (true ∷ cs) = cong (true ∷_) (recover {Γ} cs)
  recover {Γ} (false ∷ cs) = cong (false ∷_) (recover {Γ} cs)

  letters-compose : ∀ {Γ} (u v : Word) → comp (letters {Γ} u) (letters v) ≡ letters (u ++ v)
  letters-compose [] v = sub-idˡ (letters v)
  letters-compose (c ∷ cs) v = sub-assoc (letter c) (letters cs) (letters v)
                            ∙ cong (comp (letter c)) (letters-compose cs v)

  -- Conversion of arbitrary parenthesized compositions of these sections
  -- is decidable as *actual raw substitution equality*, even though the
  -- standard environment interpreter gives each expression the same map.
  data SectionExpr : Type₀ where
    skip : SectionExpr
    step : Bool → SectionExpr
    seq : SectionExpr → SectionExpr → SectionExpr

  source : ∀ {Γ} → SectionExpr → Sub Γ Γ
  source skip = ident
  source (step b) = letter b
  source (seq t u) = comp (source t) (source u)

  word : SectionExpr → Word
  word skip = []
  word (step b) = b ∷ []
  word (seq t u) = word t ++ word u

  sound-word : ∀ {Γ} (t : SectionExpr) → source {Γ} t ≡ letters (word t)
  sound-word skip = refl
  sound-word (step b) = sym (sub-idʳ (letter b))
  sound-word (seq t u) = cong₂ comp (sound-word t) (sound-word u) ∙ letters-compose (word t) (word u)

  decide-section : ∀ {Γ} (t u : SectionExpr) → Dec (source {Γ} t ≡ source u)
  decide-section {Γ} t u with discreteList B._≟_ (word t) (word u)
  ... | yes p = yes (sound-word t ∙ cong letters p ∙ sym (sound-word u))
  ... | no reject = no λ p → reject (sym (recover {Γ} (word t))
    ∙ cong (λ σ → trace σ []) (sym (sound-word t) ∙ p ∙ sound-word u) ∙ recover {Γ} (word u))

  -- Each word acts identically on every environment of every standard
  -- ground. The source has an entire free monoid in that semantic fiber.
  module Standard {m : Level} (X : Type m) (F : X → Type m) (policy : X → X → X)
    (atom-map : Atom → X) (edge-map : ∀ a b → Edge a b → atom-map a ≡ atom-map b) where
    module M = Model X F policy atom-map edge-map

    module K = C.Standard X F policy atom-map edge-map

    -- In the displayed semantics the two completed types compute to the
    -- very same dependent sum at every substitution and actual environment.
    sigma-meaning : ∀ {Γ Δ} (a : Ty Γ) (b : Ty (Γ ▻ a)) (σ : Sub Δ Γ) (δ : M.Env Δ) →
      K.interpret (C.reindex σ (C.old (sigmaT a b))) δ ≡
      K.interpret (C.old (sigmaT (pull a σ) (pull b (up σ a)))) δ
    sigma-meaning a b σ δ = refl

    silent : ∀ {Γ} (cs : Word) (γ : M.Env Γ) → M.env (letters cs) γ ≡ γ
    silent [] γ = refl
    silent (true ∷ cs) γ = silent cs γ
    silent (false ∷ cs) γ = silent cs γ

    OverId : Con → Type (ℓ-max ℓ m)
    OverId Γ = Σ[ σ ∈ Sub Γ Γ ] (M.env σ ≡ (λ γ → γ))

    record-history : ∀ {Γ} → Word → OverId Γ
    record-history cs = letters cs , funExt (silent cs)

    read-history : ∀ {Γ} → OverId Γ → Word
    read-history (σ , _) = trace σ []

    read-record : ∀ {Γ} (cs : Word) → read-history (record-history {Γ} cs) ≡ cs
    read-record {Γ} = recover {Γ}

-- A closed name term can carry the homotopy type of the parameter of atom
-- names, even with *no* generating clock edges. Recovering terms themselves
-- from normal forms forces their carrier to have at least this homotopy level.
module ClosedNames {ℓ} (X : Type ℓ) where
  module S = ReflectedBooleanCompletion.Completion.S X (λ _ _ → ⊥*)
  module M = S.Model X (λ _ → Unit*) (λ _ k → k) (λ x → x) (λ _ _ → rec*)

  Names = S.Tm S.empty (S.name S.empty)
  put : X → Names
  put x = S.key (S.atom x)

  get : Names → X
  get t = M.val t tt*

  lower-bound : ∀ {m} (n : ℕ) (N : Type m) (normal : Names → N) (readback : N → Names) →
    ((t : Names) → readback (normal t) ≡ t) → isOfHLevel n N → isOfHLevel n X
  lower-bound n N normal readback sound = isOfHLevelRetract n
    (λ x → normal (put x)) (λ z → get (readback z)) (λ x → cong get (sound (put x)))

module CircleNames where
  open ClosedNames Circle.S¹

  no-set-readback : ∀ {m} (N : Type m) → isSet N → (normal : Names → N) (readback : N → Names) →
    ((t : Names) → readback (normal t) ≡ t) → ⊥
  no-set-readback N set normal readback sound = 0≢1-ℤ
    (sym (Circle.windingℤLoop (pos zero))
     ∙ cong Circle.winding (lower-bound 2 N normal readback sound set Circle.base Circle.base
         (Circle.intLoop (pos zero)) (Circle.intLoop (pos (suc zero))))
     ∙ Circle.windingℤLoop (pos (suc zero)))
