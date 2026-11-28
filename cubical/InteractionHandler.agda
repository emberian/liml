{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionHandler where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; fiberProjEquiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ResidentProtocol as RP
import ResidentHandler as H
import InteractionFeedback as F
open import InteractionMachine
open RP.Signature

-- One source reaction may need an entire conversation at the destination.
-- Exposing one destination offer before recursively advancing the source
-- makes this productive even for an indefinitely running interactive source.
record Adapter {ℓ} (S T : RP.Signature ℓ ℓ ℓ) : Type (ℓ-suc ℓ) where
  private module P = RP.Protocol T
  field
    Memory : World S → World T → Type ℓ
    expose : ∀ {s t} → Memory s t → Command S s → Command T t
  Reply : (s : World S) → Command S s → World T → Type ℓ
  Reply s o t = Σ[ a ∈ Answer S s o ] Memory (next S s o a) t
  field
    resolve : ∀ {s t} (w : Memory s t) (o : Command S s) (v : Answer T t (expose w o))
            → P.Program (Reply s o) (next T t (expose w o) v)

  -- The same adapter is already a handler for the finite resident language.
  finite : H.Between.Handler S T ℓ
  H.Between.Handler.State finite = Memory
  H.Between.Handler.interpret finite w o = P.call (expose w o) (resolve w o)
open Adapter

module Run {ℓ} {S T : RP.Signature ℓ ℓ ℓ} (A : Adapter S T) where
  private module D = RP.Protocol T
  Entries : World T → Type ℓ
  Entries t = Σ[ s ∈ World S ] Live S s × Memory A s t
  private module G = F.Guarded T Entries

  schedule : G.Rule
  schedule (s , m , w) = expose A w (offer m) ,
    λ b → D.bind (resolve A w (offer m) b) (λ _ (a , w') → D.ret (_ , react m a , w'))
  module Exec = G.Solve schedule
  mount : ∀ {s t} → Live S s → Memory A s t → Live T t
  mount {s} m w = Exec.close (s , m , w)

  -- This proof follows the actual external replies used for reconstruction.
  -- The saved body contains the source continuation while the repair is open.
  capture-repair : ∀ {s t} (m : Live S s) (w : Memory A s t)
      (b : Answer T t (expose A w (offer m))) (h : Cuts.Prefix (react (mount m w) b))
    → Σ[ body ∈ G.Body (Cuts.cut h) ] Exec.U.run body ≡ Cuts.resume h
  capture-repair {s} m w b = Exec.capture (schedule (s , m , w) .snd b)

  module Resolve {s t} (m : Live S s) (w : Memory A s t)
                 (b : Answer T t (expose A w (offer m))) where
    private
      Goal = Reply A s (offer m)
      k : (t' : World T) → Goal t' → G.Body t'
      k _ (a , w') = D.ret (_ , react m a , w')
    program = resolve A w (offer m) b

    history : ∀ {t'} (p : D.Program Goal t') → D.Play p → Cuts.Prefix (Exec.U.run (D.bind p k))
    history (D.ret _) _ = Cuts.here
    history (D.call o f) (a , tail) = Cuts.event a (history (f a) tail)

    receipt : (ρ : D.Play program) → Cuts.Prefix (react (mount m w) b)
    receipt = history program

    finish : ∀ {t'} (p : D.Program Goal t') (ρ : D.Play p) →
      Path (Σ (World T) (Live T)) (Cuts.cut (history p ρ) , Cuts.resume (history p ρ))
        (D.end p ρ , mount (react m (D.value p ρ .fst)) (D.value p ρ .snd))
    finish (D.ret v) _ = refl
    finish (D.call o f) (a , tail) = finish (f a) tail

    repaired = finish program

module Immediate {ℓ} (S T : RP.Signature ℓ ℓ ℓ) where
  ordinary : Adapter S T
  Memory ordinary = Wire S T
  expose ordinary w o = publish w o
  resolve ordinary w o a = RP.Protocol.ret (route w o a , rewire w o a)

  ordinary-law : ∀ {s t} (m : Live S s) (w : Wire S T s t) → Run.mount ordinary m w ≡ attach w m
  offer (ordinary-law m w i) = publish w (offer m)
  react (ordinary-law m w i) a = ordinary-law (react m (route w (offer m) a)) (rewire w (offer m) a) i

-- The new input fiber can be any family over the actual offer, and
-- warrants can depend on the precise newborn case and old answer.
module Growth {ℓ} (S : RP.Signature ℓ ℓ ℓ)
  (New : (s : World S) → Command S s → Type ℓ)
  (Ground : (s : World S) (o : Command S s) → New s o → Answer S s o → Type ℓ) where

  data Stage : Type ℓ where
    screen : World S → Stage
    owing : (s : World S) (o : Command S s) → New s o → Stage

  expanded : RP.Signature ℓ ℓ ℓ
  World expanded = Stage
  Command expanded (screen s) = Command S s
  Command expanded (owing s o n) = Unit*
  Answer expanded (screen s) o = Answer S s o ⊎ New s o
  Answer expanded (owing s o n) _ = Σ[ a ∈ Answer S s o ] Ground s o n a
  next expanded (screen s) o (inl a) = screen (next S s o a)
  next expanded (screen s) o (inr n) = owing s o n
  next expanded (owing s o n) _ (a , proof) = screen (next S s o a)

  data Synced (s : World S) : Stage → Type ℓ where
    current : Synced s (screen s)

  adapt : Adapter S expanded
  Memory adapt = Synced
  expose adapt current o = o
  resolve adapt current o (inl a) = RP.Protocol.ret (a , current)
  resolve adapt current o (inr n) =
    RP.Protocol.call tt* (λ (a , proof) → RP.Protocol.ret (a , current))

  view : ∀ {s} → Live S s → Live expanded (screen s)
  view m = Run.mount adapt m current

  inherited : ∀ {s} (m : Live S s) (a : Answer S s (offer m))
            → react (view m) (inl a) ≡ view (react m a)
  inherited m a = refl

  pending : ∀ {s} (m : Live S s) (n : New s (offer m)) → Live expanded (owing s (offer m) n)
  pending m n = react (view m) (inr n)

  donor-continues : ∀ {s} (m : Live S s) (n : New s (offer m)) (a : Answer S s (offer m))
      (p : Ground s (offer m) n a) → react (pending m n) (a , p) ≡ view (react m a)
  donor-continues m n a p = refl

-- A pending UI obligation can itself grow during its trip to a donor.
-- New evidence can depend on the particular original proof, not only
-- on the returned answer. Identify precisely the possible extensions
-- of THAT receipt, including the path back to its original evidence.
module Recheck {ℓ} (S : RP.Signature ℓ ℓ ℓ)
  (New : (s : World S) → Command S s → Type ℓ)
  (Ground : (s : World S) (o : Command S s) → New s o → Answer S s o → Type ℓ)
  (Extra : (s : World S) (o : Command S s) (n : New s o) (a : Answer S s o)
            → Ground s o n a → Type ℓ) where
  private module Old = Growth S New Ground
  private module Grown = Growth S New (λ s o n a → Σ (Ground s o n a) (Extra s o n a))

  module At {s} (m : Live S s) (n : New s (offer m)) where
    old = Old.pending m n
    grown = Grown.pending m n
    Stored = Answer Old.expanded (Old.owing s (offer m) n) (offer old)
    Accepted = Answer Grown.expanded (Grown.owing s (offer m) n) (offer grown)
    Owes : Stored → Type ℓ
    Owes (a , proof) = Extra s (offer m) n a proof
    forget : Accepted → Stored
    forget (a , proof , extra) = a , proof
    private
      pack : Accepted ≃ Σ Stored Owes
      pack = isoToEquiv (iso (λ { (a , proof , extra) → (a , proof) , extra })
                             (λ { ((a , proof) , extra) → a , proof , extra })
                             (λ _ → refl) (λ _ → refl))

    extension : (r : Stored) → fiber forget r ≃ Owes r
    extension r = Σ-cong-equiv-fst {B = λ x → x .fst ≡ r} pack
                  ∙ₑ invEquiv (fiberProjEquiv Stored Owes r)

    resume-certified : (r : Stored) (paid : Owes r)
      → react grown (r .fst , r .snd , paid) ≡ Grown.view (react m (r .fst))
    resume-certified r paid = refl
