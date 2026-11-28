{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeEnvironmentComposition where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
import PureLambdaSyntax as L
import GenerativeTelescope as S
import GenerativeTelescopeActions as C
import GenerativeTelescopeSubstitution as Z
import GenerativeVariableWarrants
import GenerativeWarrantRoutes
import GenerativeWarrants
import GenerativeFamilyChart
import GenerativeEmbedding
import PureLambdaFullCoherence
import PureLambdaDenotation
import DependentInterface
import GenerativeWarrantStructural
import GenerativeEnvironmentStore
import GenerativeEnvironmentMap

module Model {ℓ} (K T : Type ℓ) (Answers : K → T → Type ℓ) where
  private module R = GenerativeWarrantRoutes.Model K T Answers using (Receipt; read-route; edge; val-tag; val-edge; sub-edge; retag-edge)
  private module Pay = GenerativeVariableWarrants.Model K T Answers using (sub-paid)
  private module Substitution = GenerativeWarrantStructural.Model K T Answers using (substW)
  private module W = GenerativeWarrants.Model K T Answers using (WEnv; evalW)
  module B = GenerativeEmbedding.Model K T Answers using (El; sub-family; worlds)
  private module D = PureLambdaDenotation.Model K T using (Env; eval; subEnv; substitution)
  module I = DependentInterface.Model K T using (Map; identity; map; compose; syntax-map; on; tracks)
  private module F = GenerativeFamilyChart.Model K T Answers using (Graph; tagged)
  private module H = PureLambdaFullCoherence.Model K T using (module C; module G; context; Graph)
  private module G = H.G using (Env⁺; eval⁺; sub⁺)
  module Store = GenerativeEnvironmentStore.Model K T Answers
  open Store using (store)

  open GenerativeEnvironmentMap.Model K T Answers public using (write; execute)

  write-paid : ∀ {Γ Δ} {s : S.Tel Γ} {u : S.Tel Δ} (σ : L.Sub Γ Δ) (fit : Z.SubFit s u σ)
    (δ : D.Env Δ) (η : W.WEnv u δ) → Pay.sub-paid {s = s} {u = u} σ fit η (write {s = s} {u} σ fit δ η) (λ _ → refl)
  write-paid {s = s} {u} σ fit δ η v = transport-filler
    (B.sub-family σ (S.lookup s v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
    (W.evalW {s = u} (fit v) δ η)

  private
    same-slot : ∀ {Γ a} (s : S.Tel Γ) (δ : D.Env Γ) (η : W.WEnv s δ) (v : L.Var Γ a) →
      write {s = s} {s} L.idS (Z.identity {T = s}) δ η v ≡ η v
    same-slot {Γ} {a} s δ η v = R.read-route {w = w} {a}
      (refl {x = F.tagged A ε}) (refl {x = R.val-tag {w = w} {a} (ε v)})
      (sym (R.edge {w = w} {a} (R.sub-edge L.idS A ε ε (λ _ → refl) (λ _ → refl))
             (refl {x = R.val-tag {w = w} {a} (ε v)})
             (write-paid {s = s} {s} L.idS (Z.identity {T = s}) δ η v))
       ∙ sym (R.retag-edge {s = s} (sym (C.sub-id A)) (S.var v) ε η))
      where
      w : H.C.World
      w = Γ , δ
      ε : G.Env⁺ w δ
      ε = H.context δ
      A : S.Ty Γ a
      A = S.lookup s v

  execute-id : ∀ {Γ} (s : S.Tel Γ) → execute {s = s} {s} L.idS (Z.identity {T = s}) ≡ I.identity
  execute-id s i .I.syntax-map v = L.var v
  execute-id s i .I.on (δ , η) = δ , λ v → same-slot s δ η v i
  execute-id s i .I.tracks (δ , η) = refl

  -- Compare compiling the composite substitution with applying the two
  -- independently authored environment programs in succession.
  module Chain {Γ Δ Ξ} {s : S.Tel Γ} {u : S.Tel Δ} {z : S.Tel Ξ}
    (σ : L.Sub Γ Δ) (τ : L.Sub Δ Ξ) (f : Z.SubFit s u σ) (g : Z.SubFit u z τ) where
    στ : L.Sub Γ Ξ
    στ v = L.substT τ (σ v)

    direct : I.Map (store s) (store z)
    direct = execute {s = s} {z} στ (Z.compose {T = s} {u} {z} f g)

    staged : I.Map (store s) (store z)
    staged = I.compose (execute {s = s} {u} σ f) (execute {s = u} {z} τ g)

    module Run (δ : D.Env Ξ) (η : W.WEnv z δ) where
      γ : D.Env Δ
      γ = D.subEnv τ δ
      ξ : W.WEnv u γ
      ξ = write {s = u} {z} τ g δ η

      q : Path (D.Env Γ) (D.subEnv στ δ) (D.subEnv σ γ)
      q i v = D.substitution τ (σ v) δ i

      private
        w : H.C.World
        w = Ξ , δ
        ε : G.Env⁺ w δ
        ε = H.context δ
        ε′ : G.Env⁺ w γ
        ε′ v = G.eval⁺ (τ v) ε
        ε-direct : G.Env⁺ w (D.subEnv στ δ)
        ε-direct v = G.eval⁺ (στ v) ε
        ε-staged : G.Env⁺ w (D.subEnv σ γ)
        ε-staged v = G.eval⁺ (σ v) ε′
        track : PathP (λ i → G.Env⁺ w (q i)) ε-direct ε-staged
        track i v = G.sub⁺ τ (σ v) ε i

      slot : ∀ {a} (v : L.Var Γ a) → PathP (λ i → B.El (S.lookup s v) (q i) (q i v))
        (write {s = s} {z} στ (Z.compose {T = s} {u} {z} f g) δ η v) (write {s = s} {u} σ f γ ξ v)
      slot {a} v = R.read-route {w = w} {a}
        (λ i → F.tagged A (track i)) (R.val-edge {w = w} {a} (λ i → q i v) (λ i → track i v)) receipt
        where
        A : S.Ty Γ a
        A = S.lookup s v
        V : S.Ty Δ a
        V = S.subTy σ A
        xy = D.substitution τ (σ v) δ
        joint : R.val-tag {w = w} {a} (ε-direct v) ≡ R.val-tag {w = w} {a} (ε-staged v)
        joint = R.val-edge {w = w} {a} xy (G.sub⁺ τ (σ v) ε)
        τA : F.tagged (S.subTy τ V) ε ≡ F.tagged V ε′
        τA = R.sub-edge τ V ε ε′ (λ _ → refl) (λ _ → refl)
        σA : F.tagged V ε′ ≡ F.tagged A ε-staged
        σA = R.sub-edge σ A ε′ ε-staged (λ _ → refl) (λ _ → refl)
        στA : F.tagged (S.subTy στ A) ε ≡ F.tagged A ε-direct
        στA = R.sub-edge στ A ε ε-direct (λ _ → refl) (λ _ → refl)
        inline : PathP (λ i → B.sub-family τ V δ γ (λ _ → refl) (xy i) i)
          (W.evalW {s = z} (Z.substituteHas {T = u} {U = z} g (f v)) δ η) (W.evalW {s = u} (f v) γ ξ)
        inline = subst
          (λ p → PathP (λ i → B.sub-family τ V δ γ (λ _ → refl) (p i) i)
            (W.evalW {s = z} (Z.substituteHas {T = u} {U = z} g (f v)) δ η) (W.evalW {s = u} (f v) γ ξ))
          (sym (rUnit xy))
          (Substitution.substW {s = u} {u = z} τ g (f v) δ η γ ξ (λ _ → refl) (write-paid {s = u} {z} τ g δ η))
        receipt : Path (R.Receipt w a)
          ((F.tagged A ε-direct , R.val-tag {w = w} {a} (ε-direct v)) ,
            write {s = s} {z} στ (Z.compose {T = s} {u} {z} f g) δ η v)
          ((F.tagged A ε-staged , R.val-tag {w = w} {a} (ε-staged v)) ,
            write {s = s} {u} σ f γ ξ v)
        receipt = sym (R.edge {w = w} {a} στA (refl {x = R.val-tag {w = w} {a} (ε-direct v)})
                          (write-paid {s = s} {z} στ (Z.compose {T = s} {u} {z} f g) δ η v))
          ∙ sym (R.retag-edge {s = z} (C.sub-comp σ τ A) (Z.substituteHas {T = u} {U = z} g (f v)) ε η)
          ∙ R.edge {w = w} {a} τA joint inline
          ∙ R.edge {w = w} {a} σA (refl {x = R.val-tag {w = w} {a} (ε-staged v)})
              (write-paid {s = s} {u} σ f γ ξ v)

    private
      tracks : ∀ {d} {A : Type d} {x y : A} (p : x ≡ y) →
        PathP (λ i → x ≡ p i) refl ((p ∙ refl) ∙ refl)
      tracks p = (λ i j → p (i ∧ j)) ▷ (rUnit p ∙ rUnit (p ∙ refl))

    fusion : direct ≡ staged
    fusion i .I.syntax-map v = στ v
    fusion i .I.on (δ , η) = (λ v → Run.q δ η i v) , (λ v → Run.slot δ η v i)
    fusion i .I.tracks (δ , η) j v = tracks (D.substitution τ (σ v) δ) i j
