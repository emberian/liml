{-# OPTIONS --cubical --safe --guardedness #-}
module AuthoredResidentBehavior where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; false; true; _≟_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Nat.Base using (ℕ; zero)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Maybe.Base using (Maybe)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Sigma.Properties using (discreteΣ)
open import Cubical.Relation.Nullary using (Discrete; ¬_)
import AuthoredFiniteInput as Input
import AuthoredResidentSyntax as F
import AuthoredResidentElaboration as El
import AuthoredPinnedBehavior as Pin
import AuthoredReceiptReadout as Read
import AuthoredResponseTree as T
import ScopedOperationSource as Lex
import InternalOperationResident as Resident

open Resident.Example using (module P; module M; Wire)

private
  wire? : Discrete Wire
  wire? = discreteΣ _≟_ (λ _ → discreteΣ _≟_ (λ _ → _≟_))

-- Run one actual target dialogue against a finite reply transcript. The
-- transcript is a probe: after a return, any further offered reply overruns.
module Readback {a l} {A : Bool → Type a} {Leaf : Type l}
                (finish : (w : Bool) → A w → Leaf) where
  normal : ∀ {w} → P.Program A w → T.Tree Wire Leaf
  normal {w} (P.ret v) = T.done (finish w v)
  normal (P.call c k) = T.ask c
    (normal (k (false , lift false))) (normal (k (false , lift true)))
    (normal (k (true , lift false)))  (normal (k (true , lift true)))

  run : ∀ {w} → P.Program A w → T.Word → T.Observation Wire Leaf
  run {w} (P.ret v) [] = T.returned (finish w v)
  run (P.ret v) (_ ∷ _) = T.overrun
  run (P.call c k) [] = T.question c
  run (P.call c k) ((t , b) ∷ rest) = run (k (t , lift b)) rest

  exact : ∀ {w} (t : P.Program A w) (word : T.Word) →
    T.observe (normal t) word ≡ run t word
  exact (P.ret v) [] = refl
  exact (P.ret v) (_ ∷ _) = refl
  exact (P.call c k) [] = refl
  exact (P.call c k) ((false , false) ∷ r) = exact (k (false , lift false)) r
  exact (P.call c k) ((false , true) ∷ r)  = exact (k (false , lift true)) r
  exact (P.call c k) ((true , false) ∷ r)  = exact (k (true , lift false)) r
  exact (P.call c k) ((true , true) ∷ r)   = exact (k (true , lift true)) r

-- The same decision procedure applies to a new terminal observation as
-- long as its values have decidable equality. Input enumeration includes
-- every open slot and both possible initial cuts.
module Analyze {a l} {A : Bool → Type a} {Leaf : Type l}
    (finish : (w : Bool) → A w → Leaf) (leaf? : Discrete Leaf)
    (meaning : ∀ {n} → F.Producer n → F.Env n → (w : Bool) → P.Program A w) where
  private module R = Readback finish

  normal : ∀ {n} → F.Producer n → F.Env n → Bool → T.Tree Wire Leaf
  normal p γ w = R.normal (meaning p γ w)

  observe : ∀ {n} → F.Producer n → F.Env n → Bool → T.Word → T.Observation Wire Leaf
  observe p γ w = R.run (meaning p γ w)

  Agree : ∀ {n} → F.Producer n → F.Producer n → Type _
  Agree p q = ∀ γ w word → observe p γ w word ≡ observe q γ w word

  Counter : ∀ {n} → F.Producer n → F.Producer n → Type _
  Counter {n} p q = Σ[ γ ∈ F.Env n ] Σ[ w ∈ Bool ] Σ[ word ∈ T.Word ]
    ¬ (observe p γ w word ≡ observe q γ w word)

  sound : ∀ {n} {p q : F.Producer n} → normal p ≡ normal q → Agree p q
  sound {p = p} {q} eq γ w word =
    sym (R.exact (meaning p γ w) word) ∙ cong (λ f → T.observe (f γ w) word) eq ∙
    R.exact (meaning q γ w) word

  complete : ∀ {n} {p q : F.Producer n} → Agree p q → normal p ≡ normal q
  complete {p = p} {q} agrees = funExt λ γ → funExt λ w → T.complete λ word →
    R.exact (meaning p γ w) word ∙ agrees γ w word ∙ sym (R.exact (meaning q γ w) word)

  Code : ℕ → Type _
  Code n = Input.Table n (λ _ _ → T.Tree Wire Leaf)

  canonical : ∀ {n} → F.Producer n → Code n
  canonical {n} p = Input.tabulate {n} (normal p)

  decode : ∀ {n} → Code n → F.Env n → Bool → T.Tree Wire Leaf
  decode {n} = Input.lookup {n} {P = λ _ _ → T.Tree Wire Leaf}

  decodes : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) →
    decode {n} (canonical p) γ w ≡ normal p γ w
  decodes {n} p = Input.lookup-tabulate {n} (normal p)

  code-sound : ∀ {n} {p q : F.Producer n} → canonical p ≡ canonical q → Agree p q
  code-sound {n} {p} {q} eq = sound {p = p} {q} (funExt λ γ → funExt λ w →
    sym (decodes p γ w) ∙ cong (λ t → decode {n} t γ w) eq ∙ decodes q γ w)

  code-complete : ∀ {n} {p q : F.Producer n} → Agree p q → canonical p ≡ canonical q
  code-complete {n} {p} {q} h =
    cong (Input.tabulate {n} {P = λ _ _ → T.Tree Wire Leaf}) (complete {p = p} {q} h)

  compare : ∀ {n} (p q : F.Producer n) → (normal p ≡ normal q) ⊎ Counter p q
  compare {n} p q with Input.select {n = n}
    {P = λ γ w → normal p γ w ≡ normal q γ w}
    {X = λ γ w → Σ[ word ∈ T.Word ] ¬ (observe p γ w word ≡ observe q γ w word)}
    one
    where
      one : (γ : F.Env n) (w : Bool) → (normal p γ w ≡ normal q γ w) ⊎
        (Σ[ word ∈ T.Word ] ¬ (observe p γ w word ≡ observe q γ w word))
      one γ w with T.distinguish wire? leaf? (normal p γ w) (normal q γ w)
      ... | inl eq = inl eq
      ... | inr (word , clash) = inr (word , λ eq →
        clash (R.exact (meaning p γ w) word ∙ eq ∙ sym (R.exact (meaning q γ w) word)))
  ... | inl match = inl (funExt λ γ → funExt (match γ))
  ... | inr witness = inr witness

  compare-code : ∀ {n} (p q : F.Producer n) → (canonical p ≡ canonical q) ⊎ Counter p q
  compare-code {n} p q with compare p q
  ... | inl eq = inl (cong (Input.tabulate {n} {P = λ _ _ → T.Tree Wire Leaf}) eq)
  ... | inr witness = inr witness

  decide : ∀ {n} (p q : F.Producer n) → Agree p q ⊎ Counter p q
  decide p q with compare p q
  ... | inl eq = inl (sound {p = p} {q} eq)
  ... | inr witness = inr witness

-- Transporting a descriptor may also transport its law witness. This
-- observation is defined on the ambient space of actual core receipts.
module Ambient = Analyze (λ z → Read.read {z}) Read.read? El.dispatch-semantics

-- A caller retaining the particular authored descriptor can inspect its
-- scalar orientation witness before forgetting the descriptor frame.
module Pinned = Analyze (λ z → Pin.pinnedRead {z}) (discreteList _≟_) Pin.pinned

private module Public = Readback (λ z → Read.read {z})

compiled-readback : ∀ {G n} {w : G → Bool} (Γ : El.Stack G n) (p : F.Producer n) (g : G) →
  Public.normal (Lex.compile (M.run (M.dispatch (El.producer {w = w} Γ p)) g)) ≡
  Ambient.normal p (El.Stack.env Γ g) (w g)
compiled-readback Γ p g = cong Public.normal (El.compile-exact Γ p g)

compiled-observation : ∀ {G n} {w : G → Bool} (Γ : El.Stack G n) (p : F.Producer n) (g : G) (word : T.Word) →
  Public.run (Lex.compile (M.run (M.dispatch (El.producer {w = w} Γ p)) g)) word ≡
  T.observe (Ambient.normal p (El.Stack.env Γ g) (w g)) word
compiled-observation {w = w} Γ p g word =
  sym (Public.exact (Lex.compile (M.run (M.dispatch (El.producer {w = w} Γ p)) g)) word) ∙
  cong (λ t → T.observe t word) (compiled-readback {w = w} Γ p g)

module Submitted where
  observe : ∀ {n} → F.Producer n → F.Env n → Bool → T.Word → T.Observation Wire (Maybe Read.Observation)
  observe p γ w = Public.run (Lex.compile (El.Submission.source p γ w))

  exact : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) (word : T.Word) →
    observe p γ w word ≡ Ambient.observe p γ w word
  exact p γ w word = cong (λ t → Public.run t word) (El.Submission.exact p γ w)

  decide : ∀ {n} (p q : F.Producer n) →
    (∀ γ w word → observe p γ w word ≡ observe q γ w word) ⊎
    (Σ[ γ ∈ F.Env n ] Σ[ w ∈ Bool ] Σ[ word ∈ T.Word ] ¬ (observe p γ w word ≡ observe q γ w word))
  decide p q with Ambient.decide p q
  ... | inl same = inl λ γ w word → exact p γ w word ∙ same γ w word ∙ sym (exact q γ w word)
  ... | inr (γ , w , word , against) = inr (γ , w , word , λ eq →
    against (sym (exact p γ w word) ∙ eq ∙ exact q γ w word))

-- Verifying equality with the descriptor pinned is sufficient for every
-- ambient observation. Replacing the terminal reader preserves the command
-- and the order of both answer fields at every intermediate frontier.
forget-observation : T.Observation Wire (List Bool) → T.Observation Wire (Maybe Read.Observation)
forget-observation (T.question w) = T.question w
forget-observation (T.returned v) = T.returned (Pin.forgetWords v)
forget-observation T.overrun = T.overrun

private
  module Fixed = Readback (λ z → Pin.pinnedRead {z})

  forget-run : ∀ {w} (t : P.Program Pin.Pinned w) (word : T.Word) →
    forget-observation (Fixed.run t word) ≡ Public.run (P.bind t (λ z v → P.ret (Pin.forget v))) word
  forget-run (P.ret v) [] = cong T.returned (Pin.forget-read v)
  forget-run (P.ret v) (_ ∷ _) = refl
  forget-run (P.call c k) [] = refl
  forget-run (P.call c k) ((t , b) ∷ r) = forget-run (k (t , lift b)) r

forgets : ∀ {n} (p : F.Producer n) (γ : F.Env n) (w : Bool) (word : T.Word) →
  forget-observation (Pinned.observe p γ w word) ≡ Ambient.observe p γ w word
forgets p γ w word = forget-run (Pin.pinned p γ w) word ∙
  cong (λ t → Public.run t word) (Pin.forget-exact p γ w)

pinned-implies-ambient : ∀ {n} {p q : F.Producer n} → Pinned.Agree p q → Ambient.Agree p q
pinned-implies-ambient {p = p} {q} same γ w word = sym (forgets p γ w word) ∙
  cong forget-observation (same γ w word) ∙ forgets q γ w word

-- Two definitions that differ only in the scalar badge. Under the public
-- receipt model they agree at every command, answer and starting world.
-- A caller that retains the descriptor can distinguish them after one reply.
module Badge where
  source : ∀ {n} → Bool → F.Producer n
  source b = F.offer F.scalar (F.lit false) (F.lit false)
    (F.deliver (F.lit false) (F.lit false) (F.lit b))

  same-public : ∀ {n} → Ambient.Agree (source {n} false) (source true)
  same-public {n} = Ambient.sound {p = source {n} false} {q = source true} refl

  private
    last-bit : T.Observation Wire (List Bool) → Bool
    last-bit (T.returned (_ ∷ _ ∷ _ ∷ _ ∷ _ ∷ _ ∷ b ∷ [])) = b
    last-bit _ = false

  distinguishes : (w : Bool) → Pinned.Counter (source {zero} false) (source true)
  distinguishes w = Input.emptyEnv , w , ((false , false) ∷ []) , λ eq → false≢true (cong last-bit eq)
