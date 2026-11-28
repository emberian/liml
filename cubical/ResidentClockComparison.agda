{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentClockComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; fiber; idEquiv; isEquiv; isPropIsEquiv; invEquiv; invEq; retEq; equivΠ)
open import Cubical.Foundations.Transport using (funTypeTransp; substComposite)
open import Cubical.Foundations.Path using (PathP≃Path; compPathlEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua; uaIdEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-contractSnd; Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv; ≃-×)
open import Cubical.Functions.Fibration using (totalEquiv)
import ResidentClockPresentation as Presentation
import RequestConversion
import ResidentLanguage

-- Old and receiving clocks can take different paths through entirely
-- different families. The comparison is an arbitrary saved map, including
-- a noninvertible one. Only the receiving *transport* is inverted.
module Comparison {a b c d} {A : Type a} {B : Type b}
  (Old : A → Type c) (New : B → Type d) where
  Map : A × B → Type _
  Map s = New (snd s) → Old (fst s)

  rectify : ∀ {s t} → s ≡ t → Map s → Map t
  rectify p f u = subst Old (cong fst p) (f (subst New (sym (cong snd p)) u))

  moves : ∀ {s t} (p : s ≡ t) (f : Map s) → PathP (λ i → Map (p i)) f (rectify p f)
  moves = funTypeTransp (λ s → New (snd s)) (λ s → Old (fst s))

  -- The entire space of ways to retain the desired endpoint g. No
  -- decidability or truncation assumption about any of these types.
  comparison : ∀ {s t} (p : s ≡ t) (f : Map s) (g : Map t) →
    PathP (λ i → Map (p i)) f g ≃ (rectify p f ≡ g)
  comparison p f g = PathP≃Path (λ i → Map (p i)) f g
    ∙ₑ compPathlEquiv (sym (fromPathP (moves p f)))

  compose : ∀ {s t u} (p : s ≡ t) (q : t ≡ u) (f : Map s) →
    rectify (p ∙ q) f ≡ rectify q (rectify p f)
  compose p q f = sym (fromPathP (moves (p ∙ q) f))
    ∙ substComposite Map p q f
    ∙ cong (subst Map q) (fromPathP (moves p f))
    ∙ fromPathP (moves q (rectify p f))

module Clock {ℓ r m} {Cut : Type ℓ} {Name : Cut → Cut → Type ℓ}
  (R : Type r) (law : R → Presentation.Graph.Equation Cut Name)
  (X : Type m) (F : X → Type m) (gate : X → X → X) (home : X) where
  module G = Presentation.Graph Cut Name
  module L = G.Laws R law
  module Resident = ResidentLanguage.Machine X F gate
  module Request = RequestConversion.At X F gate
  module Reply = Comparison F F
  module Warrant = Comparison (λ q → F (gate home q)) (λ q → F (gate home q))

  module At (old new : L.Skeleton → X) (Result : X → Type m) where
    reply-keys warrant-keys : L.Skeleton → X × X
    reply-keys = λ z → old z , new z
    warrant-keys = λ z → new z , old z

    -- Reopening consumes a reply from the receiving world and uses it
    -- at the old clause. A permit held at the old gate is owed at the new.
    Adapter : L.Skeleton → Type m
    Adapter z = Reply.Map (reply-keys z) × Warrant.Map (warrant-keys z)

    module Ad = L.Raw Adapter
    module Src = L.Raw (λ z → Request.Payload home Result (old z))
    module Dst = L.Raw (λ z → Request.Payload home Result (new z))

    run : ∀ z → Adapter z → Request.Payload home Result (old z) → Request.Payload home Result (new z)
    run z (previous , permit) (w , where-to , k) = permit w , (λ v → where-to (previous v)) , λ v → k (previous v)

    module Resume (z : L.Skeleton) (u : Adapter z) (d : Request.Payload home Result (old z)) where
      module P = Resident.P
      archived = Request.enact {q = old z} d
      received = Request.enact {q = new z} (run z u d)
      previous = fst u
      Tail : F (old z) → Type m
      Tail = λ v → P.Play (d .snd .snd v)

      replay : P.Play received → P.Play archived
      replay (v , tail) = previous v , tail

      finish : (ρ : P.Play received) → P.end received ρ ≡ P.end archived (replay ρ)
      finish _ = refl

      returned : (ρ : P.Play received) → PathP (λ i → Result (finish ρ i))
        (P.value received ρ) (P.value archived (replay ρ))
      returned _ = refl

      -- Recovering a particular old play includes agreement with its
      -- whole dependent reply history. After lifting its first answer
      -- along previous, the space of compatible tails is contractible.
      -- Thus an omitted answer gives a real new guard and duplicating an
      -- answer preserves the space of choices, even for higher reply types.
      recover-play : (ρ : P.Play archived) → fiber replay ρ ≃ fiber previous (ρ .fst)
      recover-play (answer , tail) = isoToEquiv (iso split glue (λ _ → refl) (λ _ → refl))
        ∙ₑ Σ-contractSnd (λ a → isContrSinglP (λ i → Tail (a .snd (~ i))) tail)
        where
        Parts = Σ[ a ∈ fiber previous answer ] singlP (λ i → Tail (a .snd (~ i))) tail
        split : fiber replay (answer , tail) → Parts
        split ((v , rest) , e) = (v , cong fst e) , rest , λ i → snd (e (~ i))
        glue : Parts → fiber replay (answer , tail)
        glue ((v , p) , rest , q) = (v , rest) , λ i → p i , q (~ i)

      Lifts = λ (ρ : P.Play archived) → fiber previous (fst ρ)

      -- The new history remembers *which* reply lifted the old one.
      -- A user readout can discriminate lifts of the very same old play.
      histories : P.Play received ≃ Σ (P.Play archived) Lifts
      histories = totalEquiv replay ∙ₑ Σ-cong-equiv-snd recover-play

      module Modal {k} (Post : (ρ : P.Play archived) → Lifts ρ → Type k) where
        on-new : P.Play received → Type k
        on-new π = let h = fst histories π in Post (fst h) (snd h)

        diamond : P.Diamond received on-new ≃
          (Σ[ ρ ∈ P.Play archived ] Σ[ lift ∈ Lifts ρ ] Post ρ lift)
        diamond = Σ-cong-equiv-fst {B = λ h → Post (fst h) (snd h)} histories
          ∙ₑ isoToEquiv (iso (λ { ((ρ , v) , y) → ρ , v , y })
                            (λ { (ρ , v , y) → (ρ , v) , y }) (λ _ → refl) (λ _ → refl))

        box : P.Box received on-new ≃ ((ρ : P.Play archived) (lift : Lifts ρ) → Post ρ lift)
        box = equivΠ {B' = λ h → Post (fst h) (snd h)} histories (λ _ → idEquiv _)
          ∙ₑ isoToEquiv (iso (λ f ρ v → f (ρ , v)) (λ f h → f (fst h) (snd h))
                            (λ _ → refl) (λ _ → refl))

      -- Every contextual readout of the received play admits this form.
      represents : ∀ {k} (Q : P.Play received → Type k) →
        Σ[ Post ∈ ((ρ : P.Play archived) → Lifts ρ → Type k) ] (Modal.on-new Post ≡ Q)
      represents Q = (λ ρ v → Q (invEq histories (ρ , v))) , funExt (λ π → cong Q (retEq histories π))

    -- These are paths read from the reflected key graph, oriented exactly
    -- as the words (inverse letters included) in the saved archive.
    word : ∀ {a b} → G.Word a b → L.keep (G.Free.node a) ≡ L.keep (G.Free.node b)
    word w = cong L.keep (G.route w)

    reply-word : ∀ {a b} (w : G.Word a b) (u : Ad.Before) →
      Reply.rectify (cong reply-keys (word w)) (fst (u (G.Free.node a))) ≡ fst (u (G.Free.node b))
    reply-word w u = fst (Reply.comparison (cong reply-keys (word w)) _ _) (λ i → fst (u (G.route w i)))

    warrant-word : ∀ {a b} (w : G.Word a b) (u : Ad.Before) →
      Warrant.rectify (cong warrant-keys (word w)) (snd (u (G.Free.node a))) ≡ snd (u (G.Free.node b))
    warrant-word w u = fst (Warrant.comparison (cong warrant-keys (word w)) _ _) (λ i → snd (u (G.route w i)))

    -- The word may be stored as actual reflected Key syntax in any
    -- contextual environment. Decoding that code preserves its route,
    -- and hence preserves its particular conjugated reply map.
    module Reflected (Γ : G.Free.S.Con) (γ : G.Free.M.Env Γ) where
      module K = G.Free.In Γ γ

      code : ∀ {a b} → G.Word a b → G.Free.S.atom {Γ} a ≡ G.Free.S.atom b
      code w = cong K.embed (G.route w)

      reconstruct : ∀ {a b} (w : G.Word a b) → cong K.observe (code w) ≡ G.route w
      reconstruct w i j = K.retract (G.route w j) i

      read-reply : ∀ {a b} (w : G.Word a b) (u : Ad.Before) →
        Reply.rectify (cong (λ k → reply-keys (L.keep (K.observe k))) (code w)) (fst (u (G.Free.node a)))
        ≡ fst (u (G.Free.node b))
      read-reply {a} w u = cong (λ p → Reply.rectify (cong (λ x → reply-keys (L.keep x)) p) (fst (u (G.Free.node a))))
        (reconstruct w) ∙ reply-word w u

    before : Ad.Before → Src.Before → Dst.Before
    before u d k = run (L.keep k) (u k) (d k)

    -- Each face is a real request payload. Evaluating the named filler
    -- adapts its warrant, reply-directed destination, and dependent tail
    -- simultaneously. Keeping merely its four boundaries forgets this action.
    adapt-cell : ∀ {u d} → Ad.Guards u → Src.Guards d → Dst.Guards (before u d)
    adapt-cell u₂ d₂ j i k = run (L.cell j i k) (u₂ j i k) (d₂ j i k)

    enacted-cell : ∀ {u d} (u₂ : Ad.Guards u) (d₂ : Src.Guards d) (j : R) →
      SquareP (λ i k → Resident.P.Program Result home)
        (λ k → Request.enact ((before u d) (G.route (G.Equation.lhs (law j)) k)))
        (λ k → Request.enact ((before u d) (G.route (G.Equation.rhs (law j)) k)))
        (λ _ → Request.enact ((before u d) (G.Free.node (G.Equation.start (law j)))))
        (λ _ → Request.enact ((before u d) (G.Free.node (G.Equation.finish (law j)))))
    enacted-cell {u} {d} u₂ d₂ j i k = Request.enact {q = new (L.cell j i k)} (adapt-cell {u} {d} u₂ d₂ j i k)

    -- Starting with independently saved adapters at the cuts has an
    -- earlier obligation. A pair of conjugacy witnesses must be chosen
    -- for every named edge before its composites can pay any relation.
    Points = (x : Cut) → Adapter (L.keep (G.Free.node x))

    line : ∀ {a b} → Name a b → L.keep (G.Free.node a) ≡ L.keep (G.Free.node b)
    line e = cong L.keep (G.Free.edge _ _ e)

    Edge : Points → ∀ {a b} → Name a b → Type m
    Edge u {a} {b} e = PathP (λ i → Adapter (line e i)) (u a) (u b)

    edge-payments : (u : Points) {a b : Cut} (e : Name a b) →
      Edge u e ≃ ((Reply.rectify (cong reply-keys (line e)) (fst (u a)) ≡ fst (u b))
               × (Warrant.rectify (cong warrant-keys (line e)) (snd (u a)) ≡ snd (u b)))
    edge-payments u {a} {b} e = isoToEquiv (iso split glue (λ _ → refl) (λ _ → refl))
      ∙ₑ ≃-× (Reply.comparison (cong reply-keys (line e)) _ _)
             (Warrant.comparison (cong warrant-keys (line e)) _ _)
      where
      Lines =
        PathP (λ i → Reply.Map (reply-keys (line e i))) (fst (u a)) (fst (u b))
        × PathP (λ i → Warrant.Map (warrant-keys (line e i))) (snd (u a)) (snd (u b))
      split : Edge u e → Lines
      split s = (λ i → fst (s i)) , (λ i → snd (s i))
      glue : Lines → Edge u e
      glue (r , w) i = r i , w i

    Edges = λ (u : Points) → (a b : Cut) (e : Name a b) → Edge u e

    trace : (u : Points) → Edges u → Ad.Before
    trace u w (G.Free.node a) = u a
    trace u w (G.Free.edge a b e i) = w a b e i

    choices : Points → Type (ℓ-max (ℓ-max ℓ r) m)
    choices = λ u → Σ[ w ∈ Edges u ] Ad.Guards (trace u w)
    at-cuts : Ad.After → Points
    at-cuts h a = h (L.keep (G.Free.node a))

    from-cuts : (u : Points) → fiber at-cuts u ≃ choices u
    from-cuts u = invEquiv (Σ-cong-equiv-fst {B = λ h → at-cuts h ≡ u} install)
      ∙ₑ invEquiv (fiberProjEquiv Points choices u)
      where
      read : Ad.Before → Σ Points Edges
      read h = (λ x → h (G.Free.node x)) , (λ a b e i → h (G.Free.edge a b e i))
      η : (h : Ad.Before) → trace (fst (read h)) (snd (read h)) ≡ h
      η h i (G.Free.node x) = h (G.Free.node x)
      η h i (G.Free.edge a b e j) = h (G.Free.edge a b e j)
      graph = isoToEquiv (iso (λ { (v , w) → trace v w }) read η (λ _ → refl))
      assemble : Σ Points choices ≃ Σ (Σ Points Edges) (λ k → Ad.Guards (trace (fst k) (snd k)))
      assemble = isoToEquiv (iso (λ { (v , w , s) → (v , w) , s })
        (λ { ((v , w) , s) → v , w , s }) (λ _ → refl) (λ _ → refl))
      install = assemble ∙ₑ Σ-cong-equiv-fst {B = Ad.Guards} graph ∙ₑ invEquiv Ad.coordinates

    -- A receipt can pin the old reply, a selected route, or its payment.
    -- Only a coherent family of named filler squares completes THIS map.
    module Archived {h} (Receipt : Ad.Before → Type h) where
      module Pin = Ad.Receipt Receipt
      extensions : (saved : Σ Ad.Before Receipt) →
        fiber Pin.keep-receipt saved ≃ Ad.Guards (fst saved)
      extensions = Pin.classify

-- Inspect a single named idle=idle square in the same reflected-word
-- presentation. The archive is identity on an arbitrary T across the
-- entire free graph. Both word boundaries are literally identical.
module IdentityCell {t} (T : Type t) where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Empty.Base using (⊥)
  module G = Presentation.Graph Unit (λ _ _ → ⊥)
  module L = G.Laws Unit (λ _ → G.equate tt tt G.idle G.idle)

  Sheet = Path (T ≡ T) refl refl

  interpret : Sheet → L.Skeleton → Type t
  interpret α (L.keep x) = T
  interpret α (L.cell r i j) = α i j

  module Compare (old new : Sheet) where
    module D = L.Raw (λ x → interpret new x → interpret old x)
    saved : D.Before
    saved _ x = x

    Guard = D.Guards saved

    -- Although arbitrary maps were allowed in the interior, all are
    -- equivalences: isEquiv is propositional and the boundary is the
    -- saved identity. Univalence turns the full filling into equality
    -- of the two chosen sheets, including their boundary condition.
    detects : Guard → new ≡ old
    detects g = sym stationary ∙ fromPathP {A = λ k → Shape (ua (idEquiv T) k)} cube
      where
      Shape = λ (U : Type t) → Path (U ≡ U) refl refl
      u = g tt
      e : SquareP (λ i j → isEquiv (u i j))
            (λ _ → snd (idEquiv T)) (λ _ → snd (idEquiv T))
            (λ _ → snd (idEquiv T)) (λ _ → snd (idEquiv T))
      e = isSet→SquareP (λ i j → isProp→isSet (isPropIsEquiv (u i j))) _ _ _ _
      cube : PathP (λ k → Shape (ua (idEquiv T) k)) new old
      cube k i j = ua (u i j , e i j) k
      stationary : subst Shape (ua (idEquiv T)) new ≡ new
      stationary = cong (λ p → subst Shape p new) uaIdEquiv ∙ substRefl {B = Shape} new

    installs : new ≡ old → Guard
    installs p = subst (λ α → (r : Unit) → SquareP (λ i j → new i j → α i j)
                       (λ _ x → x) (λ _ x → x) (λ _ x → x) (λ _ x → x))
                       p (λ _ _ _ x → x)

module DeliveredSheets where
  open import Cubical.Data.Unit.Base using (Unit; tt)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Int using (ℤ; pos; 0≢1-ℤ)
  open import Cubical.HITs.S1.Base using (S¹)
  import RequestClockSheets as Live
  module Cell = IdentityCell S¹
  module At (m n : ℤ) where
    module C = Cell.Compare (Live.sheet m) (Live.sheet n)

    -- Live.reads-sheet is measured by a resident clock. The original
    -- construction also replays a separately delivered reply (Live.delivers).
    necessary : C.Guard → n ≡ m
    necessary g = sym (Live.reads-sheet n) ∙ cong Live.read-sheet (C.detects g) ∙ Live.reads-sheet m

    sufficient : n ≡ m → C.Guard
    sufficient h = C.installs (cong Live.sheet h)

  unequal-sheets : At.C.Guard (pos 1) (pos 0) → ⊥
  unequal-sheets g = 0≢1-ℤ (At.necessary (pos 1) (pos 0) g)
