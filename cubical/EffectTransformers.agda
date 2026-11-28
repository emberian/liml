{-# OPTIONS --cubical --safe --guardedness #-}
module EffectTransformers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)

-- Positions are completed executions. Their endpoints are indices in a
-- shared world of observations. Distinct protocols can map their own final
-- cuts into this world without identifying their operations or replies.
record Container {w : Level} (W : Type w) (s p : Level) : Type (ℓ-suc (ℓ-max w (ℓ-max s p))) where
  field
    Shape : Type s
    Pos : Shape → Type p
    end : (t : Shape) → Pos t → W

module At {w s p : Level} {W : Type w} (C : Container W s p) where
  open Container C public

  Tree : ∀ {a} → (W → Type a) → Type (ℓ-max s (ℓ-max p a))
  Tree F = Σ[ t ∈ Shape ] ((u : Pos t) → F (end t u))

  map : ∀ {a b} {F : W → Type a} {G : W → Type b} →
        ((x : W) → F x → G x) → Tree F → Tree G
  map f (t , k) = t , λ v → f (end t v) (k v)

  Origins : Shape → W → Type (ℓ-max w p)
  Origins t x = Σ[ u ∈ Pos t ] end t u ≡ x

module Between {w s p t q : Level} {W : Type w}
               (C : Container W s p) (D : Container W t q) where
  private module L = At C
  private module R = At D

  Strategy = (s : L.Shape) → R.Tree (L.Origins s)

  execute : ∀ {a} → Strategy → (F : W → Type a) → L.Tree F → R.Tree F
  execute m F (s , k) = R.map {F = L.Origins s} {G = F} (λ x origin → subst F (snd origin) (k (fst origin))) (m s)

  module Probe (h : Level) where
    a = ℓ-max h (ℓ-max w p)
    Family = W → Type a
    Action = (F : Family) → L.Tree F → R.Tree F

    Natural : Action → Type _
    Natural op = (F G : Family) (f : (x : W) → F x → G x) (v : L.Tree F) →
                 R.map f (op F v) ≡ op G (L.map f v)

    private
      Generic : L.Shape → Family
      Generic s x = Lift {j = h} (L.Origins s x)

      seed : (s : L.Shape) → L.Tree (Generic s)
      seed s = s , λ p → lift (p , refl)

    -- One program invocation per shape, with each leaf bearing the
    -- name of its own receipt at the identity clock path.
    read : Action → Strategy
    read op s = R.map {F = Generic s} {G = L.Origins s} (λ _ → lower) (op (Generic s) (seed s))

    private
      evaluate : {F : Family} {s : L.Shape} (k : (p : L.Pos s) → F (L.end s p)) →
                 (x : W) → Generic s x → F x
      evaluate {F} k x (lift (u , p)) = subst F p (k u)

    sound : (op : Action) → Natural op → (F : Family) (x : L.Tree F) →
            execute (read op) F x ≡ op F x
    sound op nat F (s , k) = nat (Generic s) F (evaluate {F = F} {s = s} k) (seed s)
                            ∙ cong (op F) (λ i → s , λ v → substRefl {B = F} (k v) i)

    private
      move-origin : ∀ {s} (u : L.Pos s) {x : W} (p : L.end s u ≡ x) →
        lower (subst (Generic s) p (lift (u , refl))) ≡ (u , p)
      move-origin {s} u = J (λ _ p → lower (subst (Generic s) p (lift (u , refl))) ≡ (u , p))
        (cong lower (substRefl {B = Generic s} (lift (u , refl))))

    recover : (m : Strategy) → read (execute m) ≡ m
    recover m i s = m s .fst , λ q → move-origin (fst (m s .snd q)) (snd (m s .snd q)) i

    -- Strategies reconstructed from the effects themselves commute with
    -- every family map, including maps out of higher result types.
    natural : (m : Strategy) → Natural (execute m)
    natural m F G f (s , k) i = m s .fst , λ q → compare (m s .snd q) i
      where
      compare : ∀ {x} (u : L.Origins s x) →
        f x (subst F (snd u) (k (fst u))) ≡ subst G (snd u) (f _ (k (fst u)))
      compare (v , p) = J (λ x p → f x (subst F p (k v)) ≡ subst G p (f _ (k v)))
        (cong (f _) (substRefl {B = F} (k v)) ∙ sym (substRefl {B = G} (f _ (k v)))) p

    reconstruct : (op : Action) → Natural op → execute (read op) ≡ op
    reconstruct op law i F x = sound op law F x i

    -- Equal behavior at every family determines the output shape,
    -- the chosen source receipts, and their endpoint paths together.
    fully-faithful : (m n : Strategy) →
      ((F : Family) (x : L.Tree F) → execute m F x ≡ execute n F x) → m ≡ n
    fully-faithful m n h = sym (recover m) ∙ cong read (λ i F x → h F x i) ∙ recover n

    complete : (op op′ : Action) → Natural op → Natural op′ → read op ≡ read op′ → op ≡ op′
    complete op op′ law law′ e =
      sym (reconstruct op law) ∙ cong (λ s → execute s) e ∙ reconstruct op′ law′

module Composition {w s p t q u r : Level} {W : Type w}
                   (C : Container W s p) (D : Container W t q) (E : Container W u r) where
  private module L = At C
  private module M = At D
  private module R = At E
  private module LM = Between C D
  private module MR = Between D E
  private module LR = Between C E

  compose : LM.Strategy → MR.Strategy → LR.Strategy
  compose f g s = target , λ v → fst (back (fst (previous v))) ,
                              snd (back (fst (previous v))) ∙ snd (previous v)
    where
    back = snd (f s)
    target = fst (g (fst (f s)))
    previous = snd (g (fst (f s)))

  runs : (f : LM.Strategy) (g : MR.Strategy) → ∀ {a} (F : W → Type a) (v : L.Tree F) →
         LR.execute (compose f g) F v ≡ MR.execute g F (LM.execute f F v)
  runs f g F (s , k) i = fst (g (fst (f s))) , λ v →
    substComposite F (snd (snd (f s) (fst (prev v)))) (snd (prev v)) (k (fst (snd (f s) (fst (prev v))))) i
    where prev = snd (g (fst (f s)))
