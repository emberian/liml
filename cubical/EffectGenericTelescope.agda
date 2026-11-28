{-# OPTIONS --cubical --safe --guardedness #-}
module EffectGenericTelescope where

open import Cubical.Foundations.Prelude hiding (empty; comp; Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; idEquiv; invEq; fiber)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-assoc-≃; Σ-cong-equiv-snd; ΣPathTransport≃PathΣ; Σ-contractSnd; ≃-×)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥; ⊥*; rec; elim*)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Bool.Base using (true; false)
import ReflectedRelationBase as RB
import EffectGenericHistory as History

-- Each ticket binder may compute its key from all earlier lexical entries.
-- The slot index distinguishes equal grants issued at different positions.
module For {ℓ m : Level} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ)
           (G : RB.Over.Ground Atom Edge m) where
  module H = History.For Atom Edge G
  module O = RB.Over Atom Edge
  module S = O.S
  module Concrete = O.Sem G
  module Inv = H.Inventory

  mutual
    data Telescope : Type ℓ where
      nil : Telescope
      world flag : Telescope → Telescope
      grant : (t : Telescope) → S.Key (context t) → Telescope

    context : Telescope → S.Con
    context nil = S.empty
    context (world t) = S.names (context t)
    context (flag t) = context t S.▻ S.bool (context t)
    context (grant t q) = context t S.▻ S.reply q

  Slot : Telescope → Type m
  Slot nil = ⊥*
  Slot (world t) = Slot t
  Slot (flag t) = Slot t
  Slot (grant t q) = Slot t ⊎ Unit* {m}

  lexical : (t : Telescope) → Concrete.Env (context t) → H.Inventory
  Inv.Slot (lexical t γ) = Slot t
  Inv.entry (lexical nil γ) = elim*
  Inv.entry (lexical (world t) (γ , x)) = Inv.entry (lexical t γ)
  Inv.entry (lexical (flag t) (γ , b)) = Inv.entry (lexical t γ)
  Inv.entry (lexical (grant t q) (γ , u)) (inl k) = Inv.entry (lexical t γ) k
  Inv.entry (lexical (grant t q) (γ , u)) (inr _) = Concrete.val-key q γ , u

  module Catalogue (I : H.Inventory) where
    module B = H.Basis I
    module R = B.R.Core
    module L = O.Sem B.ground

    -- An origin includes the actual path in the dependent total space.
    Origin : H.Grant → Type m
    Origin = H.Origin I

    module _ {x : H.World} where
      ticket-origins : {y : H.World} (p : x ≡ y) (u : H.Ticket y) →
        (Σ[ v ∈ B.Symbol x ] PathP (λ i → H.Ticket (p i)) (B.read x v) u) ≃ Origin (y , u)
      ticket-origins = J
        (λ y p → (u : H.Ticket y) →
          (Σ[ v ∈ B.Symbol x ] PathP (λ i → H.Ticket (p i)) (B.read x v) u) ≃ Origin (y , u))
        (λ u → Σ-assoc-≃ ∙ₑ Σ-cong-equiv-snd (λ j → ΣPathTransport≃PathΣ (Inv.entry I j) (x , u)))

    Tagged : (t : Telescope) → Concrete.Env (context t) → Type m
    Tagged t δ = Σ[ γ ∈ L.Env (context t) ] R.envR (context t) γ δ

    Choices : (t : Telescope) → Concrete.Env (context t) → Type m
    Choices nil _ = Unit*
    Choices (world t) (δ , x) = Choices t δ
    Choices (flag t) (δ , b) = Choices t δ
    Choices (grant t q) (δ , u) = Choices t δ × Origin (Concrete.val-key q δ , u)

    private
      distribute : ∀ {a b c d} {A : Type a} {B : A → Type b} {C : A → Type c}
          {D : (x : A) → B x → C x → Type d} →
          (Σ[ xb ∈ Σ A B ] Σ[ e ∈ C (fst xb) ] D (fst xb) (snd xb) e) ≃
          (Σ[ xe ∈ Σ A C ] Σ[ b ∈ B (fst xe) ] D (fst xe) b (snd xe))
      distribute = isoToEquiv (iso (λ { ((a , b) , c , d) → (a , c) , b , d })
                                   (λ { ((a , c) , b , d) → (a , b) , c , d })
                                   (λ _ → refl) (λ _ → refl))

      names-at : (y : H.World) → isContr (Σ[ x ∈ H.World ] x ≡ y)
      names-at y = (y , refl) , λ { (x , h) i → h (~ i) , (λ j → h (~ i ∨ j)) }

      flag-id : (b : R.Flag) → R.FlagR b b
      flag-id (lift true) = lift RB.ttR
      flag-id (lift false) = lift RB.ffR

      flag-unique : ∀ {b c} (d : R.FlagR c b) →
                    Path (Σ[ x ∈ R.Flag ] R.FlagR x b) (b , flag-id b) (c , d)
      flag-unique (lift RB.ttR) = refl
      flag-unique (lift RB.ffR) = refl

      flags-at : (b : R.Flag) → isContr (Σ[ c ∈ R.Flag ] R.FlagR c b)
      flags-at b = (b , flag-id b) , λ t → flag-unique (snd t)

    catalogue : (t : Telescope) (δ : Concrete.Env (context t)) → Tagged t δ ≃ Choices t δ
    catalogue nil δ = isoToEquiv (iso snd (λ _ → tt* , tt*) (λ _ → refl) (λ _ → refl))
    catalogue (world t) (δ , y) =
      distribute ∙ₑ Σ-contractSnd (λ _ → names-at y) ∙ₑ catalogue t δ
    catalogue (flag t) (δ , b) =
      distribute ∙ₑ Σ-contractSnd (λ _ → flags-at b) ∙ₑ catalogue t δ
    catalogue (grant t q) (δ , u) =
      distribute ∙ₑ Σ-cong-equiv-snd (λ { (γ , e) → ticket-origins (R.KeyVal q γ δ e) u }) ∙ₑ
      ≃-× (catalogue t δ) (idEquiv _)

    -- All signed entries and their identity witnesses are sufficient, and
    -- every symbolic execution environment produces such entries.
    covers : (t : Telescope) (δ : Concrete.Env (context t)) →
             ((j : Slot t) → Origin (Inv.entry (lexical t δ) j)) → Choices t δ
    covers nil δ hit = tt*
    covers (world t) (δ , x) hit = covers t δ hit
    covers (flag t) (δ , b) hit = covers t δ hit
    covers (grant t q) (δ , u) hit = covers t δ (λ j → hit (inl j)) , hit (inr tt*)

    symbolize : (t : Telescope) (δ : Concrete.Env (context t)) →
                ((j : Slot t) → Origin (Inv.entry (lexical t δ) j)) → Tagged t δ
    symbolize t δ h = invEq (catalogue t δ) (covers t δ h)

    lookup : (t : Telescope) (δ : Concrete.Env (context t)) → Choices t δ →
             ((j : Slot t) → Origin (Inv.entry (lexical t δ) j))
    lookup nil δ c = elim*
    lookup (world t) (δ , x) c = lookup t δ c
    lookup (flag t) (δ , b) c = lookup t δ c
    lookup (grant t q) (δ , u) (c , last) (inl j) = lookup t δ c j
    lookup (grant t q) (δ , u) (c , last) (inr _) = last

    private
      recover : (t : Telescope) (δ : Concrete.Env (context t)) (c : Choices t δ) →
                covers t δ (lookup t δ c) ≡ c
      recover nil δ c = refl
      recover (world t) (δ , x) c = recover t δ c
      recover (flag t) (δ , b) c = recover t δ c
      recover (grant t q) (δ , u) (c , last) i = recover t δ c i , last

      pointwise : (t : Telescope) (δ : Concrete.Env (context t))
                  (s : (j : Slot t) → Origin (Inv.entry (lexical t δ) j)) (j : Slot t) →
                  lookup t δ (covers t δ s) j ≡ s j
      pointwise nil δ s = elim*
      pointwise (world t) (δ , x) s = pointwise t δ s
      pointwise (flag t) (δ , b) s = pointwise t δ s
      pointwise (grant t q) (δ , u) s (inl j) = pointwise t δ (λ k → s (inl k)) j
      pointwise (grant t q) (δ , u) s (inr tt*) = refl

    -- This accounts for every way to realize the lexical telescope in I,
    -- including multiple identifications of one ticket along clock loops.
    exact : (t : Telescope) (δ : Concrete.Env (context t)) →
            Tagged t δ ≃ ((j : Slot t) → Origin (Inv.entry (lexical t δ) j))
    exact t δ = catalogue t δ ∙ₑ isoToEquiv (iso (lookup t δ) (covers t δ)
                               (λ s → funExt (pointwise t δ s)) (recover t δ))

  -- Every concrete telescope lifts into its own lexical basis, also after
  -- adding all the particular replies observed in a finite history.
  module WithAnswers (t : Telescope) (δ : Concrete.Env (context t)) where
    open import Cubical.Data.List.Base using (List)
    inventory : List H.Grant → H.Inventory
    inventory = H.extend (lexical t δ)

    lift-lexical : (gs : List H.Grant) → Catalogue.Tagged (inventory gs) t δ
    lift-lexical gs = Catalogue.symbolize (inventory gs) t δ (λ j → inl j , refl)

    module Execution {x a} (c : S.Cmd (context t) x a) where
      p = Concrete.execute c δ

      -- Each use must cite a lexical grant or a reply received *before*
      -- this request. The witness identifies both the cut and the value.
      warrant : (z : H.Pending p) → H.Origin (inventory (H.before p z)) (H.spent p z)
      warrant z = A.warrant z (H.supplies (lexical t δ) gs)
        where
        gs = H.before p z
        module B = H.Basis (inventory gs)
        e = lift-lexical gs
        module A = B.At c (fst e) δ (snd e)

      -- The two environments need not offer any unused tickets. The symbols
      -- for this run are indexed by its particular list of received answers.
      module Replay (τ : Concrete.P.Play p) where
        gs = H.received p τ
        module B = H.Basis (inventory gs)
        e = lift-lexical gs
        module A = B.At c (fst e) δ (snd e)
        module Trace = B.R.Trace a {fst e} {δ} (snd e)

        replay : Σ[ σ ∈ B.Sym.P.Play A.p ] Trace.PlayR A.compare σ τ
        replay = A.symbolic-execution τ (H.supplies (lexical t δ) gs)

      -- With no lexical grants the program must terminate before making a
      -- request, even when the ground has inhabited ticket fibers everywhere.
      unfinanced : (Slot t → ⊥) →
        Σ[ v ∈ Concrete.El a (δ , Concrete.val-key x δ) ] p ≡ Concrete.P.ret v
      unfinanced none = decide p warrant
        where
        decide : ∀ {s} (q : Concrete.P.Program (λ w → Concrete.El a (δ , w)) s) →
          ((z : H.Pending q) → H.Origin (inventory (H.before q z)) (H.spent q z)) →
          Σ[ v ∈ Concrete.El a (δ , s) ] q ≡ Concrete.P.ret v
        decide (Concrete.P.ret v) justify = v , refl
        decide (Concrete.P.call o k) justify with justify (inl tt*)
        ... | inl j , _ = rec (none j)
        ... | inr j , _ = rec (lower j)

    module Output {x} (out : S.Key (S.names (context t)))
                  (c : S.Cmd (context t) x (S.reply out)) where
      p = Concrete.execute c δ
      ending : Concrete.P.Play p → H.Grant
      ending τ = Concrete.val-key out (δ , Concrete.P.end p τ) , Concrete.P.value p τ

      -- A returned ticket may travel around a nontrivial clock path. The
      -- source occurrence and that path survive in the untruncated answer.
      result : (τ : Concrete.P.Play p) → H.Origin (inventory (H.received p τ)) (ending τ)
      result τ = A.result τ (H.supplies (lexical t δ) gs)
        where
        gs = H.received p τ
        module B = H.Basis (inventory gs)
        e = lift-lexical gs
        module A = B.TicketResult out c (fst e) δ (snd e)

      -- A ticket-producing command cannot inhabit a grant-free lexical
      -- context with a concrete environment. Both its possible first
      -- steps would have to cite a grant before any reply has arrived.
      cannot-mint : (Slot t → ⊥) → ⊥
      cannot-mint none = audit p (λ z → fst (Run.warrant z)) (λ τ → fst (result τ))
        where
        module Run = Execution c
        empty-stock : Inv.Slot (inventory Cubical.Data.List.Base.[]) → ⊥
        empty-stock (inl s) = none s
        empty-stock (inr s) = lower s

        audit : ∀ {w} (q : Concrete.P.Program (λ z → H.Ticket (Concrete.val-key out (δ , z))) w) →
          ((z : H.Pending q) → Inv.Slot (inventory (H.before q z))) →
          ((τ : Concrete.P.Play q) → Inv.Slot (inventory (H.received q τ))) → ⊥
        audit (Concrete.P.ret v) _ r = empty-stock (r tt*)
        audit (Concrete.P.call o k) w _ = empty-stock (w (inl tt*))
