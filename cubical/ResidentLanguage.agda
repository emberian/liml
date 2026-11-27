{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentLanguage where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv.Base using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)

open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Bool.Base using (Bool)
import DependentSyntax
import ResidentProtocol as RP

-- gate names the capability required to ask q at the current cut x.
-- A reply and the warrant for asking may themselves carry higher paths.
module Machine {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open DependentSyntax.Language X F public

  signature : RP.Signature ℓ ℓ ℓ
  RP.Signature.World signature = X
  RP.Signature.Command signature x = Σ[ q ∈ X ] (F (gate x q) × (F q → X))
  RP.Signature.Answer signature x (q , permit , route) = F q
  RP.Signature.next signature x (q , permit , route) = route

  module P = RP.Protocol signature

  -- The word after 'demand' is open at one more declaration. Its world is
  -- computed by a source term in that extended context. Every value that can
  -- reach the protocol interpreter here comes from the pure object language.
  data Body {G : Type ℓ} (Γ : Con G) (x : G → X) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    finish : {t : (g : G) → A (x g)} → Tm G (λ g → A (x g)) t → Body Γ x A
    choose : {v : G → Lift {j = ℓ} Bool} →
             Tm G (λ _ → Lift {j = ℓ} Bool) v → (Bool → Body Γ x A) → Body Γ x A
    demand : {q : G → X} {u : (g : G) → F (gate (x g) (q g))}
               {y : Σ G (λ g → F (q g)) → X} →
             (key : Tm G (λ _ → X) q) → Tm G (λ g → F (gate (x g) (q g))) u →
             Tm (Σ G (λ g → F (q g))) (λ _ → X) y →
             Body (extend Γ (evidence key)) y A → Body Γ x A

  denote : ∀ {G Γ x A} → Body {G} Γ x A → (g : G) → P.Program A (x g)
  denote (finish t) g = P.ret (meaning t g)
  denote (choose flag arms) g = denote (arms (lower (meaning flag g))) g
  denote (demand key permit route k) g =
    P.call (meaning key g , meaning permit g , (λ v → meaning route (g , v)))
           (λ v → denote k (g , v))

  specialiseBody : ∀ {G D Γ x A} {Δ : Con D} {s : D → G} →
                   Body Γ x A → Sub D G s → Body Δ (λ d → x (s d)) A
  specialiseBody (finish t) σ = finish (inst t σ)
  specialiseBody (choose flag arms) σ = choose (inst flag σ) (λ v → specialiseBody (arms v) σ)
  specialiseBody (demand key permit route k) σ =
    demand (inst key σ) (inst permit σ) (inst route (liftSub σ))
           (specialiseBody k (liftSub σ))

  specialise-sound : ∀ {G D Γ x A} {Δ : Con D} {s : D → G}
    (b : Body Γ x A) (σ : Sub D G s) (d : D) →
    denote (specialiseBody {Δ = Δ} b σ) d ≡ denote b (s d)
  specialise-sound (finish t) σ d = refl
  specialise-sound {Δ = Δ} {s = s} (choose flag arms) σ d = specialise-sound {Δ = Δ} (arms (lower (meaning flag (s d)))) σ d
  specialise-sound {Δ = Δ} {s = s} (demand key permit route k) σ d i =
    P.call (meaning key (s d) , meaning permit (s d) , (λ v → meaning route (s d , v))) (λ v → specialise-sound {Δ = extend Δ (evidence (inst key σ))} k (liftSub σ) (d , v) i)

  -- An effectful contextual quotation carries the typing derivation for
  -- its cut, the result family over a cut, and its still-open source.
  record Image {G : Type ℓ} (Γ : Con G) (A : X → Type ℓ) : Type (ℓ-suc ℓ) where
    constructor archive
    field
      cut : G → X
      atCut : Tm G (λ _ → X) cut
      resultTy : Ty One (λ z → A (snd z))
      body : Body Γ cut A
  open Image public

  spliceImage : ∀ {G D Γ A} {Δ : Con D} {s : D → G} → Image Γ A → Sub D G s → Image Δ A
  spliceImage (archive x term a b) σ = archive _ (inst term σ) a (specialiseBody b σ)

  splice-compose : ∀ {E D G} {Γ : Con G} {Δ : Con D} {Θ : Con E} {A : X → Type ℓ}
    {s : D → G} {r : E → D} (img : Image Γ A) (σ : Sub D G s) (τ : Sub E D r) (e : E) →
    denote (body (spliceImage {Δ = Θ} (spliceImage {Δ = Δ} img σ) τ)) e ≡
    denote (body (spliceImage {Δ = Θ} img (after σ τ))) e
  splice-compose {Δ = Δ} {Θ = Θ} img σ τ e =
    specialise-sound {Δ = Θ} (body (spliceImage {Δ = Δ} img σ)) τ e ∙
    specialise-sound {Δ = Δ} (body img) σ _ ∙
    sym (specialise-sound {Δ = Θ} (body img) (after σ τ) e)

  -- Big-step derivations for SOURCE syntax. Each input in a successful run
  -- really inhabits the binder of that demand, at that history.
  Run : ∀ {G Γ x A} → Body {G} Γ x A → G → Type ℓ
  Run (finish t) g = Unit*
  Run (choose flag arms) g = Run (arms (lower (meaning flag g))) g
  Run (demand key permit route k) g = Σ[ v ∈ F (meaning key g) ] Run k (g , v)

  stop : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → X
  stop {x = x} (finish t) g _ = x g
  stop (choose flag arms) g ρ = stop (arms (lower (meaning flag g))) g ρ
  stop (demand key permit route k) g (v , tail) = stop k (g , v) tail

  result : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : Run b g) → A (stop b g ρ)
  result (finish t) g _ = meaning t g
  result (choose flag arms) g ρ = result (arms (lower (meaning flag g))) g ρ
  result (demand key permit route k) g (v , tail) = result k (g , v) tail

  encode : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g → P.Play (denote b g)
  encode (finish t) g _ = tt*
  encode (choose flag arms) g ρ = encode (arms (lower (meaning flag g))) g ρ
  encode (demand key permit route k) g (v , tail) = v , encode k (g , v) tail

  decode : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → P.Play (denote b g) → Run b g
  decode (finish t) g _ = tt*
  decode (choose flag arms) g ρ = decode (arms (lower (meaning flag g))) g ρ
  decode (demand key permit route k) g (v , tail) = v , decode k (g , v) tail

  encode-decode : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : P.Play (denote b g)) →
    encode b g (decode b g ρ) ≡ ρ
  encode-decode (finish t) g tt* = refl
  encode-decode (choose flag arms) g ρ = encode-decode (arms (lower (meaning flag g))) g ρ
  encode-decode (demand key permit route k) g (v , tail) i = v , encode-decode k (g , v) tail i

  decode-encode : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : Run b g) →
    decode b g (encode b g ρ) ≡ ρ
  decode-encode (finish t) g tt* = refl
  decode-encode (choose flag arms) g ρ = decode-encode (arms (lower (meaning flag g))) g ρ
  decode-encode (demand key permit route k) g (v , tail) i = v , decode-encode k (g , v) tail i

  run-adequacy : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) → Run b g ≃ P.Play (denote b g)
  run-adequacy b g = isoToEquiv (iso (encode b g) (decode b g) (encode-decode b g) (decode-encode b g))

  stop-adequacy : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : Run b g) →
    stop b g ρ ≡ P.end (denote b g) (encode b g ρ)
  stop-adequacy (finish t) g ρ = refl
  stop-adequacy (choose flag arms) g ρ = stop-adequacy (arms (lower (meaning flag g))) g ρ
  stop-adequacy (demand key permit route k) g (v , tail) = stop-adequacy k (g , v) tail

  result-adequacy : ∀ {G Γ x A} (b : Body {G} Γ x A) (g : G) (ρ : Run b g) →
    PathP (λ i → A (stop-adequacy b g ρ i)) (result b g ρ) (P.value (denote b g) (encode b g ρ))
  result-adequacy (finish t) g ρ = refl
  result-adequacy (choose flag arms) g ρ = result-adequacy (arms (lower (meaning flag g))) g ρ
  result-adequacy (demand key permit route k) g (v , tail) = result-adequacy k (g , v) tail

  -- A continuation at a leaf is written in that leaf's telescope, including
  -- each earlier answer. The discriminant can give the two arms different
  -- shapes. No endpoint-only function is needed to build a continuation.
  Following : ∀ {G Γ x A} → (B : X → Type ℓ) → Body {G} Γ x A → Type (ℓ-suc ℓ)
  Following {Γ = Γ} {x = x} B (finish _) = Body Γ x B
  Following B (choose flag arms) = (i : Bool) → Following B (arms i)
  Following B (demand key permit route k) = Following B k

  graft : ∀ {G Γ x A B} (b : Body {G} Γ x A) → Following B b → Body Γ x B
  graft (finish e) k = k
  graft (choose flag arms) ks = choose flag (λ v → graft (arms v) (ks v))
  graft (demand key permit route k) ks = demand key permit route (graft k ks)

  residual : ∀ {G Γ x A B} (b : Body {G} Γ x A) → Following B b →
             (g : G) (ρ : Run b g) → P.Program B (stop b g ρ)
  residual (finish e) k g _ = denote k g
  residual (choose flag arms) ks g ρ = residual (arms (lower (meaning flag g))) (ks (lower (meaning flag g))) g ρ
  residual (demand key permit route k) ks g (v , tail) = residual k ks (g , v) tail

  split : ∀ {G Γ x A B} (b : Body {G} Γ x A) (ks : Following B b) (g : G) →
    Run (graft b ks) g → Σ[ ρ ∈ Run b g ] P.Play (residual b ks g ρ)
  split (finish e) k g τ = tt* , encode k g τ
  split (choose flag arms) ks g τ = split (arms (lower (meaning flag g))) (ks (lower (meaning flag g))) g τ
  split (demand key permit route k) ks g (v , tail) =
    let ρ , δ = split k ks (g , v) tail in (v , ρ) , δ

  join : ∀ {G Γ x A B} (b : Body {G} Γ x A) (ks : Following B b) (g : G) →
    (Σ[ ρ ∈ Run b g ] P.Play (residual b ks g ρ)) → Run (graft b ks) g
  join (finish e) k g (_ , τ) = decode k g τ
  join (choose flag arms) ks g τ = join (arms (lower (meaning flag g))) (ks (lower (meaning flag g))) g τ
  join (demand key permit route k) ks g ((v , tail) , τ) = v , join k ks (g , v) (tail , τ)

  split-join : ∀ {G Γ x A B} (b : Body {G} Γ x A) (ks : Following B b) (g : G)
    (τ : Σ[ ρ ∈ Run b g ] P.Play (residual b ks g ρ)) → split b ks g (join b ks g τ) ≡ τ
  split-join (finish e) k g (tt* , τ) i = tt* , encode-decode k g τ i
  split-join (choose flag arms) ks g τ = split-join (arms (lower (meaning flag g))) (ks (lower (meaning flag g))) g τ
  split-join (demand key permit route k) ks g ((v , tail) , τ) i =
    let h = split-join k ks (g , v) (tail , τ) i in (v , fst h) , snd h

  join-split : ∀ {G Γ x A B} (b : Body {G} Γ x A) (ks : Following B b) (g : G)
    (ρ : Run (graft b ks) g) → join b ks g (split b ks g ρ) ≡ ρ
  join-split (finish e) k g ρ = decode-encode k g ρ
  join-split (choose flag arms) ks g τ = join-split (arms (lower (meaning flag g))) (ks (lower (meaning flag g))) g τ
  join-split (demand key permit route k) ks g (v , tail) i = v , join-split k ks (g , v) tail i

  resume-adequacy : ∀ {G Γ x A B} (b : Body {G} Γ x A) (ks : Following B b) (g : G) →
    Run (graft b ks) g ≃ (Σ[ ρ ∈ Run b g ] P.Play (residual b ks g ρ))
  resume-adequacy b ks g = isoToEquiv (iso (split b ks g) (join b ks g)
                                            (split-join b ks g) (join-split b ks g))

  module ContinuationTransport {G : Type ℓ} {Γ : Con G} {x : G → X} {A B : X → Type ℓ}
                              (b : Body Γ x A) (ks : Following B b) where
    History = Σ G (Run b)
    cutAfter : History → X
    cutAfter (g , ρ) = stop b g ρ
    remaining : (s : History) → P.Program B (cutAfter s)
    remaining (g , ρ) = residual b ks g ρ

    continuation-path : {s t : History} (p : s ≡ t) →
      PathP (λ i → P.Program B (cutAfter (p i))) (remaining s) (remaining t)
    continuation-path p i = remaining (p i)

    continuation-square : {s t : History} {p q : s ≡ t} (h : p ≡ q) →
      PathP (λ j → PathP (λ i → P.Program B (cutAfter (h j i))) (remaining s) (remaining t))
            (continuation-path p) (continuation-path q)
    continuation-square h j = continuation-path (h j)

  -- Regrouping source continuations preserves the whole program, even if
  -- the second continuation needs intermediate replies discarded by its result.
  nest : ∀ {G Γ x A B C} (b : Body {G} Γ x A) (ks : Following B b) →
         Following C (graft b ks) → Following C b
  nest (finish _) k h = graft k h
  nest (choose _ arms) ks hs i = nest (arms i) (ks i) (hs i)
  nest (demand _ _ _ k) ks hs = nest k ks hs

  graft-assoc : ∀ {G Γ x A B C} (b : Body {G} Γ x A) (ks : Following B b)
    (hs : Following C (graft b ks)) → graft (graft b ks) hs ≡ graft b (nest b ks hs)
  graft-assoc (finish _) k h = refl
  graft-assoc (choose f arms) ks hs i = choose f (λ v → graft-assoc (arms v) (ks v) (hs v) i)
  graft-assoc (demand q a y k) ks hs i = demand q a y (graft-assoc k ks hs i)
