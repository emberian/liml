{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentRegrading where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (tt*)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma.Base using (_×_)
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as E
import InternalOperationResident as Resident
open Resident.Example using (module P; module M; R; Wire; Answer; query)
import ScopedOperationSource as Lex

private
  variable n m : ℕ

-- Splicing beneath a new physical reply never changes what the two new
-- binders denote. Both sides of this square can inspect all older slots.
post-splice : (σ : F.Subst n m) (γ : F.Env m) (r : Answer) →
  F.pull (F.lift₂ σ) (E.post γ r) ≡ E.post (F.pull σ γ) r
post-splice σ γ (t , b) = F.read-lift₂ σ (lower b) t γ

wire-splice : (σ : F.Subst n m) (c : F.Wire n) (γ : F.Env m) →
  E.request (F.wire-sub σ c) γ ≡ E.request c (F.pull σ γ)
wire-splice σ (F.wire w k t) γ i = F.read-splice σ w γ i , F.read-splice σ k γ i , F.read-splice σ t γ i

under-reply : (σ : F.Subst n m) (e : F.Expr (suc (suc n))) (γ : F.Env m) (r : Answer) →
  F.read (F.splice (F.lift₂ σ) e) (E.post γ r) ≡ F.read e (E.post (F.pull σ γ) r)
under-reply σ e γ r = F.read-splice (F.lift₂ σ) e (E.post γ r) ∙ cong (F.read e) (post-splice σ γ r)

module Methods (s : F.Mode) (k w a : Bool) where
  module A = E.Method s k w a

  branch : (b : F.Expr n) (y z : F.Method n) (γ : F.Env n) (u : Bool) →
    A.interpret (F.ifM b y z) γ u ≡ F.choose (F.read b γ) (A.interpret y γ u) (A.interpret z γ u)
  branch b y z γ u with F.read b γ
  ... | true = refl
  ... | false = refl

  splice : (σ : F.Subst n m) (t : F.Method n) (γ : F.Env m) (u : Bool) →
    A.interpret (F.method-sub σ t) γ u ≡ A.interpret t (F.pull σ γ) u
  splice σ (F.askM c t) γ u =
    (λ i → P.call left (λ r → (splice (F.lift₂ σ) t (E.post γ r) (fst left) ∙
      cong (λ v → A.interpret t v (fst left)) (post-splice σ γ r)) i)) ∙
    (λ i → P.call (p i) (λ r → A.interpret t (E.post (F.pull σ γ) r) (fst (p i))))
    where
    left = E.request (F.wire-sub σ c) γ
    p = wire-splice σ c γ
  splice σ (F.ifM b y z) γ u = branch (F.splice σ b) (F.method-sub σ y) (F.method-sub σ z) γ u ∙
    (λ i → F.choose (F.read-splice σ b γ i) (splice σ y γ u i) (splice σ z γ u i)) ∙
    sym (branch b y z (F.pull σ γ) u)
  splice σ (F.deliver tag t b) γ u i =
    P.call (query (F.read-splice σ tag γ i) (E.target s k a)) (λ r →
      P.ret (E.packReply s k w a (under-reply σ t γ r i) (under-reply σ b γ r i)))

-- Both the preinstalled argument and all future calls to the captured
-- method move across the cut. A method is checked at arbitrary future
-- arguments and call worlds, even on a driver saved prior to invocation.
driver-splice : (σ : F.Subst n m) (s : F.Mode) (γ : F.Env m) (k a : Bool)
  (t : F.Method (suc (suc n))) (w : Bool) →
  E.driver s γ k a (F.method-sub (F.lift₂ σ) t) w ≡ E.driver s (F.pull σ γ) k a t w
driver-splice σ F.scalar γ k a t w i = M.driver (E.descriptor F.scalar k)
  (λ u x → (Methods.splice F.scalar k u (fst x) (F.lift₂ σ) t (F.push (fst x) (F.push u γ)) u ∙
    cong (λ δ → E.Method.interpret F.scalar k u (fst x) t δ u) (F.read-lift₂ σ (fst x) u γ)) i) (a , tt*)
driver-splice σ F.packet γ k a t w i = M.driver (E.descriptor F.packet k)
  (λ u x → (Methods.splice F.packet k u (fst x) (F.lift₂ σ) t (F.push (fst x) (F.push u γ)) u ∙
    cong (λ δ → E.Method.interpret F.packet k u (fst x) t δ u) (F.read-lift₂ σ (fst x) u γ)) i) (a , tt*)

producer-branch : (b : F.Expr n) (p q : F.Producer n) (γ : F.Env n) (u : Bool) →
  E.meaningP (F.ifP b p q) γ u ≡ F.choose (F.read b γ) (E.meaningP p γ u) (E.meaningP q γ u)
producer-branch b p q γ u with F.read b γ
... | true = refl
... | false = refl

producer-splice : (σ : F.Subst n m) (p : F.Producer n) (γ : F.Env m) (w : Bool) →
  E.meaningP (F.producer-sub σ p) γ w ≡ E.meaningP p (F.pull σ γ) w
producer-splice σ (F.offer s k a t) γ w = cong P.ret
  (driver-splice σ s γ (F.read (F.splice σ k) γ) (F.read (F.splice σ a) γ) t w ∙
   (λ i → E.driver s (F.pull σ γ) (F.read-splice σ k γ i) (F.read-splice σ a γ i) t w))
producer-splice σ (F.askP c p) γ w =
  (λ i → P.call left (λ r → (producer-splice (F.lift₂ σ) p (E.post γ r) (fst left) ∙
    cong (λ v → E.meaningP p v (fst left)) (post-splice σ γ r)) i)) ∙
  (λ i → P.call (route i) (λ r → E.meaningP p (E.post (F.pull σ γ) r) (fst (route i))))
  where
  left = E.request (F.wire-sub σ c) γ
  route = wire-splice σ c γ
producer-splice σ (F.ifP b p q) γ w = producer-branch (F.splice σ b) (F.producer-sub σ p) (F.producer-sub σ q) γ w ∙
  (λ i → F.choose (F.read-splice σ b γ i) (producer-splice σ p γ w i) (producer-splice σ q γ w i)) ∙
  sym (producer-branch b p q (F.pull σ γ) w)

dispatch-splice : (σ : F.Subst n m) (p : F.Producer n) (γ : F.Env m) (w : Bool) →
  E.dispatch-semantics (F.producer-sub σ p) γ w ≡ E.dispatch-semantics p (F.pull σ γ) w
dispatch-splice σ p γ w = cong (λ t → P.bind t _) (producer-splice σ p γ w)

submission-splice : (σ : F.Subst n m) (p : F.Producer n) (γ : F.Env m) (w : Bool) →
  Lex.compile (E.Submission.source (F.producer-sub σ p) γ w) ≡
  Lex.compile (E.Submission.source p (F.pull σ γ) w)
submission-splice σ p γ w = E.Submission.exact (F.producer-sub σ p) γ w ∙ dispatch-splice σ p γ w ∙
  sym (E.Submission.exact p (F.pull σ γ) w)

-- Compare the two differently typed returns through their common ticket
-- projection while retaining every physical request and intermediate cut.
module Regrade where
  Tick : Bool → Type
  Tick _ = Bool

  ticket : ∀ s k w a z → E.Method.Result s k w a z → Bool
  ticket F.scalar k w a z rr = fst (fst rr)
  ticket F.packet k w a z rr = snd (fst (fst rr))

  projected : (s : F.Mode) (k w a : Bool) → F.Method n → F.Env n → (u : Bool) → P.Program Tick u
  projected s k w a t γ u = P.bind (E.Method.interpret s k w a t γ u) λ z rr → P.ret (ticket s k w a z rr)

  trace : (dest : Bool) → F.Method n → F.Env n → (u : Bool) → P.Program Tick u
  trace d (F.deliver tag t badge) γ u = P.call (query (F.read tag γ) d) (λ r → P.ret (F.read t (E.post γ r)))
  trace d (F.askM c m) γ u = P.call (E.request c γ) (λ r → trace d m (E.post γ r) (fst (E.request c γ)))
  trace d (F.ifM b p q) γ u with F.read b γ
  ... | true = trace d p γ u
  ... | false = trace d q γ u

  erases : (s : F.Mode) (k w a : Bool) (t : F.Method n) (γ : F.Env n) (u : Bool) →
    projected s k w a t γ u ≡ trace (E.target s k a) t γ u
  erases F.scalar k w a (F.deliver tag t badge) γ u = refl
  erases F.packet k w a (F.deliver tag t badge) γ u = refl
  erases s k w a (F.askM c t) γ u i = P.call (E.request c γ) (λ r →
    erases s k w a t (E.post γ r) (fst (E.request c γ)) i)
  erases s k w a (F.ifM b t f) γ u with F.read b γ
  ... | true = erases s k w a t γ u
  ... | false = erases s k w a f γ u

  -- The same deterministic responder is used on either side. Its last
  -- reached cut already detects every change of the borrowed destination.
  last-cut : ∀ {u} → P.Program Tick u → Bool
  last-cut {u} (P.ret _) = u
  last-cut (P.call _ k) = last-cut (k (false , lift false))

  observed-target : (d : Bool) (m : F.Method n) (γ : F.Env n) (u : Bool) → last-cut (trace d m γ u) ≡ d
  observed-target d (F.askM c m) γ u = observed-target d m (E.post γ (false , lift false)) (fst (E.request c γ))
  observed-target d (F.ifM b t f) γ u with F.read b γ
  ... | true = observed-target d t γ u
  ... | false = observed-target d f γ u
  observed-target d (F.deliver tag t b) γ u = refl

  module Cuts (s t : F.Mode) (key call arg : Bool) (m : F.Method n) (γ : F.Env n) (u : Bool) where
    SameTree = projected s key call arg m γ u ≡ projected t key call arg m γ u
    SameCut = E.target s key arg ≡ E.target t key arg

    rebuild : SameCut → SameTree
    rebuild p = erases s key call arg m γ u ∙ cong (λ d → trace d m γ u) p ∙ sym (erases t key call arg m γ u)

    detect : SameTree → SameCut
    detect q = sym (observed-target (E.target s key arg) m γ u) ∙
      cong last-cut (sym (erases s key call arg m γ u) ∙ q ∙ erases t key call arg m γ u) ∙
      observed-target (E.target t key arg) m γ u

  -- One side may splice an arbitrary contextual substitution into its
  -- captured key, argument and provider; the other may instead change
  -- the descriptor and interpret the old method in the pulled-back world.
  -- The exact iff measures equality of *observable executions*, so it
  -- remains informative when the arities of the two full replies differ.
  module Square (σ : F.Subst n m) (γ : F.Env m) (key arg : F.Expr n) (call : Bool)
    (body : F.Method (suc (suc n))) where
    γ′ = F.pull σ γ
    k = F.read key γ′
    a = F.read arg γ′
    k′ = F.read (F.splice σ key) γ
    a′ = F.read (F.splice σ arg) γ

    written normal : F.Mode → P.Program Tick call
    written s = projected s k′ call a′ (F.method-sub (F.lift₂ σ) body) (F.push a′ (F.push call γ)) call
    normal s = projected s k call a body (F.push a (F.push call γ′)) call

    along : (s : F.Mode) → written s ≡ normal s
    along s =
      cong (λ tree → P.bind tree (λ z rr → P.ret (ticket s k′ call a′ z rr)))
        (Methods.splice s k′ call a′ (F.lift₂ σ) body (F.push a′ (F.push call γ)) call) ∙
      cong (λ δ → projected s k′ call a′ body δ call) (F.read-lift₂ σ a′ call γ) ∙
      (λ i → projected s (F.read-splice σ key γ i) call (F.read-splice σ arg γ i) body
        (F.push (F.read-splice σ arg γ i) (F.push call γ′)) call)

    module Same = Cuts F.scalar F.packet k call a body (F.push a (F.push call γ′)) call

    commute : k ≡ a → written F.scalar ≡ normal F.packet
    commute p = along F.scalar ∙ Same.rebuild p

    necessary : written F.scalar ≡ normal F.packet → k ≡ a
    necessary p = Same.detect (sym (along F.scalar) ∙ p)

-- Deliver a new resident packet by filling the free slots of a received
-- packet with expressions from a different lexical context. Slot zero
-- corresponds to the first encoded expression in the supplied table.
module Packets where
  open import Cubical.Data.List.Base using (List; []; _∷_; length)
  open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂)
  open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
  open import Cubical.Data.Maybe.Properties using (¬nothing≡just)
  open import Cubical.Relation.Nullary using (Dec; yes; no)
  import AuthoredResidentWords as W

  Code = W.Words

  quote-sub : ∀ n {m} → F.Subst n m → List Code
  quote-sub 0 σ = []
  quote-sub (suc n) {m} σ = W.Expr.encode m (σ F.here) ∷ quote-sub n (λ v → σ (F.there v))

  Table : List Code → ℕ → Type
  Table bs m = Σ[ σ ∈ F.Subst (length bs) m ] quote-sub (length bs) σ ≡ bs

  private
    cons : ∀ {n m} → F.Expr m → F.Subst n m → F.Subst (suc n) m
    cons e σ F.here = e
    cons e σ (F.there i) = σ i

    form : {A : Type} (encode : A → Code) (decode : Code → Maybe A)
      (sound : ∀ w t → decode w ≡ just t → encode t ≡ w)
      (complete : ∀ w t → encode t ≡ w → decode w ≡ just t)
      (w : Code) → Dec (Σ[ t ∈ A ] encode t ≡ w)
    form {A} encode decode sound complete w = inspect (decode w) refl
      where
      inspect : (r : Maybe A) → decode w ≡ r → Dec (Σ[ t ∈ A ] encode t ≡ w)
      inspect (just t) e = yes (t , sound w t e)
      inspect nothing e = no λ { (t , p) → ¬nothing≡just (sym e ∙ complete w t p) }

  parse-table : ∀ m bs → Dec (Table bs m)
  parse-table m [] = yes ((λ ()) , refl)
  parse-table m (b ∷ bs) with form (W.Expr.encode m) (W.Expr.decode m)
    (W.Expr.accepts m) (W.Expr.from-encoding m) b
  ... | no bad = no λ { (σ , p) → bad (σ F.here , cons-inj₁ p) }
  ... | yes (e , h) with parse-table m bs
  ...   | no bad = no λ { (σ , p) → bad ((λ v → σ (F.there v)) , cons-inj₂ p) }
  ...   | yes (σ , p) = yes (cons e σ , cong₂ _∷_ h p)

  record Prepared (m : ℕ) (bs : List Code) (input : Code) : Type where
    width = length bs
    field
      table : Table bs m
      written : F.Producer width
      encoded : W.Producer.encode width written ≡ input

    σ = fst table
    relocated = F.producer-sub σ written
    output = W.Producer.encode m relocated

    -- This packet is accepted at the receiving arity and can be sent on.
    receives : W.Producer.decode m output ≡ just relocated
    receives = W.Producer.round m relocated

    run : ∀ γ w → Lex.compile (E.Submission.source relocated γ w) ≡
      Lex.compile (E.Submission.source written (F.pull σ γ) w)
    run = submission-splice σ written

    -- An intermediary may rebase this already-rebased packet. Collapsing
    -- the two splicings preserves the exact output words, not only play.
    again : ∀ {k} (τ : F.Subst m k) →
      W.Producer.encode k (F.producer-sub τ relocated) ≡ W.Producer.encode k (F.producer-sub (F.after σ τ) written)
    again τ = cong (W.Producer.encode _) (F.producer-comp σ τ written)

  prepare : (m : ℕ) (bs : List Code) (input : Code) → Dec (Prepared m bs input)
  prepare m bs input with parse-table m bs
  ... | no bad = no (λ p → bad (Prepared.table p))
  ... | yes table with form (W.Producer.encode (length bs)) (W.Producer.decode (length bs))
    (W.Producer.accepts (length bs)) (W.Producer.from-encoding (length bs)) input
  ...   | no bad = no (λ p → bad (Prepared.written p , Prepared.encoded p))
  ...   | yes (t , path) = yes (record { table = table ; written = t ; encoded = path })
