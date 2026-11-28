{-# OPTIONS --cubical --safe --guardedness #-}
module InternalOperationCode where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.HITs.SetQuotients.Base using ([_])
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Empty.Base using (⊥; ⊥*)
open import Cubical.Data.Bool using (Bool; not; notEquiv)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sum.Base using (_⊎_)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaNormal as L
import PureLambdaDenotation as Dn
import PureLambdaCanonical as Canon
import PureLambdaStability as Stable
import PureLambdaSubstitutions as NS
import ScopedOperation as O

-- A point and a path generator in the code language. Turning the chart
-- changes its orientation witness. The code itself contains no Agda function.
data Chart : Type where
  origin : Chart
  turn : origin ≡ origin

Orientation : Chart → Type
Orientation origin = Bool
Orientation (turn i) = ua notEquiv i

flips : (b : Bool) → subst Orientation turn b ≡ not b
flips = uaβ notEquiv

Terms : (s : Level) → Type (ℓ-suc s)
Terms s = L.Ctx → L.Ty → Type s

data Family {s} (T : Terms s) (Γ : L.Ctx) : L.Ty → Type s where
  name : Family T Γ L.key
  scalar : Family T Γ L.ticket
  reply : T Γ L.key → Family T Γ L.ticket
  pi : ∀ {a b} → Family T Γ a → Family T (Γ L.▻ a) b → Family T Γ (a L.⇒ b)
  sigma : ∀ {a b} → Family T Γ a → Family T (Γ L.▻ a) b → Family T Γ (a L.⊗ b)

-- E is the selected first-order vocabulary of primitive law instructions.
-- Its interpreter lives in Basis. Rows or functions supplied by the host
-- are never stored as children of the constructors of the core language.
data Law {s} (T : Terms s) (E : L.Ctx → Type) (Γ : L.Ctx) : Type s where
  allow deny : Law T E Γ
  ground : T Γ L.key → T Γ L.ticket → Law T E Γ
  equal : ∀ {a} → T Γ a → T Γ a → Law T E Γ
  follows : ℕ → Law T E Γ
  badge : Chart → Law T E Γ
  both either : Law T E Γ → Law T E Γ → Law T E Γ
  foreign : E Γ → Law T E Γ

-- Call world, argument, reply and reached cut are distinct successive
-- binders. All fields are syntax under a fixed finite telescope.
record Shape {s} (T : Terms s) (E : L.Ctx → Type) (Γ : L.Ctx) : Type s where
  constructor fields
  field
    {input output} : L.Ty
    argument : Family T (Γ L.▻ L.key) input
    response : Family T (Γ L.▻ L.key L.▻ input) output
    successor : T (Γ L.▻ L.key L.▻ input L.▻ output) L.key
    contract : Law T E (Γ L.▻ L.key L.▻ input L.▻ output L.▻ L.key)

desc : ∀ {s} {T : Terms s} {E Γ a b} → Family T (Γ L.▻ L.key) a →
  Family T (Γ L.▻ L.key L.▻ a) b → T (Γ L.▻ L.key L.▻ a L.▻ b) L.key →
  Law T E (Γ L.▻ L.key L.▻ a L.▻ b L.▻ L.key) → Shape T E Γ
desc = fields

OpCode NormalCode Presented : (L.Ctx → Type) → L.Ctx → Type
OpCode = Shape L.Term
NormalCode = Shape L.Nf
Presented = Shape Canon.Presented

record Basis {ℓ} (W Ticket : Type ℓ) (E : L.Ctx → Type) : Type (ℓ-suc ℓ) where
  private module D = Dn.Model W Ticket
  field
    Answers : W → Ticket → Type ℓ
    Trace : ℕ → W → W → Type ℓ
    route : ∀ n x y → Trace n x y → x ≡ y
    read-law : ∀ {Γ} → E Γ → D.Env Γ → (x y : W) → x ≡ y → Type ℓ

module Decode {ℓ} (W Ticket : Type ℓ) {E : L.Ctx → Type} (basis : Basis W Ticket E) where
  module D = Dn.Model W Ticket
  private module B = Basis basis

  module With {s} {T : Terms s} (eval : ∀ {Γ a} → T Γ a → D.Env Γ → D.Val a) where
    family : ∀ {Γ a} → Family T Γ a → D.Env Γ → D.Val a → Type ℓ
    family name δ x = Unit*
    family scalar δ x = Unit*
    family (reply k) δ r = B.Answers (eval k δ) r
    family (pi A C) δ f = (x : D.Val _) → family A δ x → family C (D.extend δ x) (f x)
    family (sigma A C) δ v = family A δ (fst v) × family C (D.extend δ (fst v)) (snd v)

    law : ∀ {Γ} → Law T E Γ → D.Env Γ → (x y : W) → x ≡ y → Type ℓ
    law allow δ x y p = Unit*
    law deny δ x y p = ⊥*
    law (ground k t) δ x y p = B.Answers (eval k δ) (eval t δ)
    law (equal l r) δ x y p = eval l δ ≡ eval r δ
    law (follows n) δ x y p = Σ (B.Trace n x y) λ h → B.route n x y h ≡ p
    law (badge c) δ x y p = Lift (Orientation c)
    law (both f g) δ x y p = law f δ x y p × law g δ x y p
    law (either f g) δ x y p = law f δ x y p ⊎ law g δ x y p
    law (foreign e) δ x y p = B.read-law e δ x y p

    operation : ∀ {Γ} → Shape T E Γ → D.Env Γ → O.Operation W
    operation c δ = record
      { Arg = λ w → Σ (D.Val C.input) (family C.argument (D.extend δ w))
      ; Reply = λ w (x , _) → Σ (D.Val C.output) (family C.response (D.extend (D.extend δ w) x))
      ; next = λ w (x , _) (r , _) → eval C.successor (D.extend (D.extend (D.extend δ w) x) r)
      ; Law = λ w (x , _) (r , _) z p →
          let here = D.extend (D.extend (D.extend δ w) x) r
          in law C.contract (D.extend here z) (eval C.successor here) z p }
      where module C = Shape c

  open With {T = L.Term} D.eval public

-- Traversal accounts for the same binders for substitution, normalization,
-- and interpretation. The meaning theorem below is quantified over all such
-- changes and their interpretation of variables and primitive instructions.
module Traversal {s t k} {T : Terms s} {U : Terms t} {E : L.Ctx → Type}
  (Maps : L.Ctx → L.Ctx → Type k) (up : ∀ {Γ Δ a} → Maps Γ Δ → Maps (Γ L.▻ a) (Δ L.▻ a))
  (term : ∀ {Γ Δ a} → Maps Γ Δ → T Γ a → U Δ a) (ext : ∀ {Γ Δ} → Maps Γ Δ → E Γ → E Δ) where

  family : ∀ {Γ Δ a} → Maps Γ Δ → Family T Γ a → Family U Δ a
  family σ name = name
  family σ scalar = scalar
  family σ (reply v) = reply (term σ v)
  family σ (pi a b) = pi (family σ a) (family (up σ) b)
  family σ (sigma a b) = sigma (family σ a) (family (up σ) b)

  law : ∀ {Γ Δ} → Maps Γ Δ → Law T E Γ → Law U E Δ
  law σ allow = allow
  law σ deny = deny
  law σ (ground k t) = ground (term σ k) (term σ t)
  law σ (equal u v) = equal (term σ u) (term σ v)
  law σ (follows n) = follows n
  law σ (badge c) = badge c
  law σ (both a b) = both (law σ a) (law σ b)
  law σ (either a b) = either (law σ a) (law σ b)
  law σ (foreign e) = foreign (ext σ e)

  code : ∀ {Γ Δ} → Maps Γ Δ → Shape T E Γ → Shape U E Δ
  code σ (fields a b d l) = fields (family σ₁ a) (family σ₂ b) (term σ₃ d) (law (up σ₃) l)
    where
    σ₁ = up σ
    σ₂ = up σ₁
    σ₃ = up σ₂

data Same (Γ : L.Ctx) : L.Ctx → Type where
  here : Same Γ Γ

up-same : ∀ {Γ Δ a} → Same Γ Δ → Same (Γ L.▻ a) (Δ L.▻ a)
up-same here = here

map-here : ∀ {s t} {T : Terms s} {U : Terms t} →
  (∀ {Γ a} → T Γ a → U Γ a) → ∀ {Γ Δ a} → Same Γ Δ → T Γ a → U Δ a
map-here f here = f

ext-here : ∀ {E : L.Ctx → Type} {Γ Δ} → Same Γ Δ → E Γ → E Δ
ext-here here e = e

module Mapping {s t} {T : Terms s} {U : Terms t} (f : ∀ {Γ a} → T Γ a → U Γ a) where
  private module M (E : L.Ctx → Type) = Traversal {T = T} {U = U} {E = E} Same up-same (map-here {T = T} {U = U} f) (ext-here {E = E})
  family : ∀ {Γ a} → Family T Γ a → Family U Γ a
  family = M.family (λ _ → ⊥) here
  law : ∀ {E Γ} → Law T E Γ → Law U E Γ
  law {E} = M.law E here
  code : ∀ {E Γ} → Shape T E Γ → Shape U E Γ
  code {E} = M.code E here

module Round {s t} {T : Terms s} {U : Terms t}
  (f : ∀ {Γ a} → T Γ a → U Γ a) (g : ∀ {Γ a} → U Γ a → T Γ a)
  (h : ∀ {Γ a} (v : T Γ a) → g (f v) ≡ v) where
  private module F = Mapping {T = T} {U = U} f
  private module G = Mapping {T = U} {U = T} g

  family : ∀ {Γ a} (A : Family T Γ a) → G.family (F.family A) ≡ A
  family name = refl
  family scalar = refl
  family (reply v) = cong reply (h v)
  family (pi a b) = cong₂ pi (family a) (family b)
  family (sigma a b) = cong₂ sigma (family a) (family b)

  law : ∀ {E Γ} (L : Law T E Γ) → G.law (F.law L) ≡ L
  law allow = refl
  law deny = refl
  law (ground k t) = cong₂ ground (h k) (h t)
  law (equal u v) = cong₂ equal (h u) (h v)
  law (follows n) = refl
  law (badge c) = refl
  law (both a b) = cong₂ both (law a) (law b)
  law (either a b) = cong₂ either (law a) (law b)
  law (foreign e) = refl

  code : ∀ {E Γ} (c : Shape T E Γ) → G.code (F.code c) ≡ c
  code (fields a b d l) i = fields (family a i) (family b i) (h d i) (law l i)

normalize : ∀ {E Γ} → OpCode E Γ → NormalCode E Γ
normalize = Mapping.code L.nf

emit : ∀ {E Γ} → NormalCode E Γ → OpCode E Γ
emit = Mapping.code L.embed

stable : ∀ {E Γ} (c : NormalCode E Γ) → normalize (emit c) ≡ c
stable = Round.code L.embed L.nf Stable.normal-stable

-- Only the pure term fields in this presentation are set quotients.
-- The formula skeleton, chart loops and foreign syntax keep all paths.
classification : ∀ {E Γ} → Presented E Γ ≃ NormalCode E Γ
classification = isoToEquiv (iso (Mapping.code Canon.canonical) (Mapping.code Canon.representative)
  (Round.code Canon.representative Canon.canonical (Cubical.Foundations.Isomorphism.Iso.rightInv Canon.canonical-iso))
  (Round.code Canon.canonical Canon.representative (Cubical.Foundations.Isomorphism.Iso.leftInv Canon.canonical-iso)))

-- Source substitutions pass under all four binders, including the reached
-- cut where the law is evaluated. E supplies reindexing for its own externs.
module Substitution {E : L.Ctx → Type} (ext : ∀ {Γ Δ} → L.Sub Γ Δ → E Γ → E Δ) where
  open Traversal {T = L.Term} {U = L.Term} {E = E} L.Sub L.liftS L.substT ext public

  -- Eliminate (one or more) saved names in an operation code before it
  -- is installed. The result still binds its own call-world and replies.
  splice : ∀ {Γ a} → OpCode E (Γ L.▻ a) → L.Term Γ a → OpCode E Γ
  splice c t = code (L.single t) c

-- A simulation of explicit environments that lifts through the four
-- binders proves *equality of decoded operations*. In particular the
-- reached-cut path in Law is typed over the moving declared successor.
module Meaning {ℓ s t k j} (W Ticket : Type ℓ) {E} (B : Basis W Ticket E)
  {T : Terms s} {U : Terms t}
  (readT : ∀ {Γ a} → T Γ a → Dn.Model.Env W Ticket Γ → Dn.Model.Val W Ticket a)
  (readU : ∀ {Γ a} → U Γ a → Dn.Model.Env W Ticket Γ → Dn.Model.Val W Ticket a)
  (Maps : L.Ctx → L.Ctx → Type k) (up : ∀ {Γ Δ a} → Maps Γ Δ → Maps (Γ L.▻ a) (Δ L.▻ a))
  (term : ∀ {Γ Δ a} → Maps Γ Δ → T Γ a → U Δ a) (ext : ∀ {Γ Δ} → Maps Γ Δ → E Γ → E Δ) where
  module D = Dn.Model W Ticket
  module V = Traversal {T = T} {U = U} Maps up term ext
  module R = Decode.With W Ticket B {T = T} readT
  module F = Decode.With W Ticket B {T = U} readU

  module Sim
    (Match : ∀ {Γ Δ} → Maps Γ Δ → D.Env Δ → D.Env Γ → Type j)
    (extend : ∀ {Γ Δ a} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → Match σ δ γ → (x : D.Val a) →
      Match (up σ) (D.extend δ x) (D.extend γ x))
    (terms : ∀ {Γ Δ a} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → Match σ δ γ → (v : T Γ a) →
      readU (term σ v) δ ≡ readT v γ)
    (extern : ∀ {Γ Δ} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → Match σ δ γ →
      (e : E Γ) (x y : W) (p : x ≡ y) →
      Basis.read-law B (ext σ e) δ x y p ≡ Basis.read-law B e γ x y p) where

    family : ∀ {Γ Δ a} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} (m : Match σ δ γ) (A : Family T Γ a) (v : D.Val a) →
      F.family (V.family σ A) δ v ≡ R.family A γ v
    family m name x = refl
    family m scalar x = refl
    family m (reply k) r = cong (λ x → Basis.Answers B x r) (terms m k)
    family m (pi A C) f i = (x : D.Val _) → family m A x i → family (extend m x) C (f x) i
    family m (sigma A C) (x , v) i = family m A x i × family (extend m x) C v i

    law : ∀ {Γ Δ} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} (m : Match σ δ γ) (q : Law T E Γ) →
      (x y : W) (p : x ≡ y) → F.law (V.law σ q) δ x y p ≡ R.law q γ x y p
    law m allow x y p = refl
    law m deny x y p = refl
    law m (ground k r) x y p i = Basis.Answers B (terms m k i) (terms m r i)
    law m (equal l r) x y p i = terms m l i ≡ terms m r i
    law m (follows n) x y p = refl
    law m (badge c) x y p = refl
    law m (both l r) x y p i = law m l x y p i × law m r x y p i
    law m (either l r) x y p i = law m l x y p i ⊎ law m r x y p i
    law m (foreign e) x y p = extern m e x y p

    operation : ∀ {Γ Δ} {σ : Maps Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} (m : Match σ δ γ) (c : Shape T E Γ) →
      F.operation (V.code σ c) δ ≡ R.operation c γ
    O.Operation.Arg (operation m (fields a b d l) i) w =
      Σ (D.Val _) λ x → family (extend m w) a x i
    O.Operation.Reply (operation m (fields a b d l) i) w (x , _) =
      Σ (D.Val _) λ r → family (extend (extend m w) x) b r i
    O.Operation.next (operation m (fields a b d l) i) w (x , _) (r , _) =
      terms (extend (extend (extend m w) x) r) d i
    O.Operation.Law (operation m (fields a b d l) i) w (x , _) (r , _) z p =
      let m′ = extend (extend (extend m w) x) r
      in law (extend m′ z) l (terms m′ d i) z p i

module Readback {ℓ} (W Ticket : Type ℓ) {E} (B : Basis W Ticket E) where
  module D = Dn.Model W Ticket
  module Raw = Decode W Ticket B
  module Normal = Raw.With {T = L.Nf} (λ n → D.eval (L.embed n))
  private
    module M = Meaning {j = ℓ} W Ticket B {T = L.Term} {U = L.Nf}
      D.eval (λ n → D.eval (L.embed n)) Same up-same
      (map-here {T = L.Term} {U = L.Nf} L.nf) (ext-here {E = E})

    EnvMatch : ∀ {Γ Δ} → Same Γ Δ → D.Env Δ → D.Env Γ → Type ℓ
    EnvMatch here δ γ = Path (D.Env _) δ γ
    lift-match : ∀ {Γ Δ a} {s : Same Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → EnvMatch s δ γ → (x : D.Val a) →
      EnvMatch (up-same s) (D.extend δ x) (D.extend γ x)
    lift-match {s = here} e x = (λ i → D.extend (e i) x)
    read-match : ∀ {Γ Δ a} {s : Same Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → EnvMatch s δ γ → (v : L.Term Γ a) →
      D.eval (L.embed (map-here {T = L.Term} {U = L.Nf} L.nf s v)) δ ≡ D.eval v γ
    read-match {s = here} {δ = δ} e v = sym (D.normalization v δ) ∙ cong (D.eval v) e
    ext-match : ∀ {Γ Δ} {s : Same Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → EnvMatch s δ γ → (e : E Γ)
      (x y : W) (p : x ≡ y) → Basis.read-law B (ext-here {E = E} s e) δ x y p ≡ Basis.read-law B e γ x y p
    ext-match {s = here} m e x y p = (λ i → Basis.read-law B e (m i) x y p)
    module N = M.Sim EnvMatch (λ {σ = s} → lift-match {s = s})
      (λ {σ = s} → read-match {s = s}) (λ {σ = s} → ext-match {s = s})

  sound : ∀ {Γ} (c : OpCode E Γ) (γ : D.Env Γ) →
    Normal.operation (normalize c) γ ≡ Raw.operation c γ
  sound c γ = N.operation {σ = here} refl c

  module Reindex (ext : ∀ {Γ Δ} → L.Sub Γ Δ → E Γ → E Δ)
    (change : ∀ {Γ Δ} (σ : L.Sub Γ Δ) (e : E Γ) (δ : D.Env Δ) (x y : W) (p : x ≡ y) →
      Basis.read-law B (ext σ e) δ x y p ≡ Basis.read-law B e (D.subEnv σ δ) x y p) where
    module S = Substitution ext
    private
      module M′ = Meaning {j = ℓ} W Ticket B {T = L.Term} {U = L.Term}
        D.eval D.eval L.Sub L.liftS L.substT ext
      LiftMatch : ∀ {Γ Δ} → L.Sub Γ Δ → D.Env Δ → D.Env Γ → Type ℓ
      LiftMatch {Γ} σ δ γ = Path (D.Env Γ) (D.subEnv σ δ) γ
      env-path : ∀ {Γ} {u v : D.Env Γ} → (∀ {a} (k : L.Var Γ a) → u k ≡ v k) → Path (D.Env Γ) u v
      env-path h i v = h v i
      shift : ∀ {Γ Δ a} {σ : L.Sub Γ Δ} {δ : D.Env Δ} {γ : D.Env Γ} → LiftMatch σ δ γ → (x : D.Val a) →
        LiftMatch (L.liftS σ) (D.extend δ x) (D.extend γ x)
      shift {σ = σ} {δ = δ} m x = env-path λ
        { L.vz → refl
        ; (L.vs v) → D.rename-eval L.wk (σ v) (D.extend δ x) ∙ (λ i → m i v) }
      module SU = M′.Sim LiftMatch (λ {σ = σ} → shift {σ = σ})
        (λ {σ = σ} {δ = δ} m t → D.substitution σ t δ ∙ cong (D.eval t) m)
        (λ {σ = σ} {δ = δ} m e x y p → change σ e δ x y p ∙ (λ i → Basis.read-law B e (m i) x y p))

    substitute : ∀ {Γ Δ} (σ : L.Sub Γ Δ) (c : OpCode E Γ) (δ : D.Env Δ) →
      Raw.operation (S.code σ c) δ ≡ Raw.operation c (D.subEnv σ δ)
    substitute σ c δ = SU.operation {σ = σ} refl c

-- A normalized descriptor can be spliced without re-emitting it. The
-- external instruction sees precisely the same raw substitution on both
-- sides of the square; its prospective evidence is not consulted.
module NormalSubstitution {E : L.Ctx → Type} (ext : ∀ {Γ Δ} → L.Sub Γ Δ → E Γ → E Δ) where
  module R = Substitution ext
  module N = Traversal {T = L.Nf} {U = L.Nf} L.Sub L.liftS (λ σ → NS.act (NS.readSub σ)) ext
  private module NF = Mapping {T = L.Term} {U = L.Nf} L.nf

  family : ∀ {Γ Δ a} (σ : L.Sub Γ Δ) (A : Family L.Term Γ a) →
    N.family σ (NF.family A) ≡ NF.family (R.family σ A)
  family σ name = refl
  family σ scalar = refl
  family σ (reply x) = cong reply (NS.normalize-substitute σ x)
  family σ (pi a b) = cong₂ pi (family σ a) (family (L.liftS σ) b)
  family σ (sigma a b) = cong₂ sigma (family σ a) (family (L.liftS σ) b)

  law : ∀ {Γ Δ} (σ : L.Sub Γ Δ) (q : Law L.Term E Γ) → N.law σ (NF.law q) ≡ NF.law (R.law σ q)
  law σ allow = refl
  law σ deny = refl
  law σ (ground k t) = cong₂ ground (NS.normalize-substitute σ k) (NS.normalize-substitute σ t)
  law σ (equal u v) = cong₂ equal (NS.normalize-substitute σ u) (NS.normalize-substitute σ v)
  law σ (follows n) = refl
  law σ (badge p) = refl
  law σ (both l r) = cong₂ both (law σ l) (law σ r)
  law σ (either l r) = cong₂ either (law σ l) (law σ r)
  law σ (foreign e) = refl

  commutes : ∀ {Γ Δ} (σ : L.Sub Γ Δ) (c : OpCode E Γ) → N.code σ (normalize c) ≡ normalize (R.code σ c)
  commutes σ (fields a b d l) i = fields (family σ₁ a i) (family σ₂ b i)
    (NS.normalize-substitute σ₃ d i) (law (L.liftS σ₃) l i)
    where
    σ₁ = L.liftS σ
    σ₂ = L.liftS σ₁
    σ₃ = L.liftS σ₂

-- Test the attempted same-rank universe on its own small space of closed
-- codes, as legitimate worlds. Admissibility here means the existence of
-- a complete, certified reply at that very world. Even allowing arbitrary
-- extern primitives cannot give a code for the complement of self-admission.
module Diagonal (E : L.Ctx → Type) (Ticket : Type) (B : Basis (OpCode E L.∅) Ticket E) where
  Code = OpCode E L.∅
  module R = Decode Code Ticket B
  private
    empty-env : R.D.Env L.∅
    empty-env ()
  op : Code → O.Operation Code
  op c = R.operation c empty-env

  Admits : Code → Code → Type
  Admits c w = Σ (O.Operation.Arg (op c) w) λ a → O.atEnd (op c) w a w

  RejectsSelf : Code → Type
  RejectsSelf c = Admits c c → ⊥

  unrepresentable : (c : Code) →
    ((w : Code) → (Admits c w → RejectsSelf w) × (RejectsSelf w → Admits c w)) → ⊥
  unrepresentable c claims = rejects (snd (claims c) rejects)
    where
    rejects : RejectsSelf c
    rejects receipt = fst (claims c) receipt receipt

-- Map an author's raw descriptor into the presentation by quotienting
-- each pure term where it occurs. The distinguishing structural and
-- chart paths are inherited from that very same descriptor.
present : ∀ {E Γ} → OpCode E Γ → Presented E Γ
present = Mapping.code {T = L.Term} {U = Canon.Presented} [_]

module Canonical where
  private
    module F = Mapping {T = L.Term} {U = Canon.Presented} [_]
    module G = Mapping {T = Canon.Presented} {U = L.Nf} Canon.canonical
    module N = Mapping {T = L.Term} {U = L.Nf} L.nf

    families : ∀ {Γ a} (A : Family L.Term Γ a) → G.family (F.family A) ≡ N.family A
    families name = refl
    families scalar = refl
    families (reply t) = refl
    families (pi a b) = cong₂ pi (families a) (families b)
    families (sigma a b) = cong₂ sigma (families a) (families b)

    laws : ∀ {E Γ} (q : Law L.Term E Γ) → G.law (F.law q) ≡ N.law q
    laws allow = refl
    laws deny = refl
    laws (ground k t) = refl
    laws (equal l r) = refl
    laws (follows n) = refl
    laws (badge c) = refl
    laws (both l r) = cong₂ both (laws l) (laws r)
    laws (either l r) = cong₂ either (laws l) (laws r)
    laws (foreign e) = refl

  computes : ∀ {E Γ} (c : OpCode E Γ) → fst classification (present c) ≡ normalize c
  computes (fields a b d l) i = fields (families a i) (families b i) (L.nf d) (laws l i)

  -- The base equality carries every intermediate code path. No discreteness
  -- of chart transitions or of the primitive instruction family is assumed.
  complete : ∀ {E Γ} (c d : OpCode E Γ) → (present c ≡ present d) ≃ (normalize c ≡ normalize d)
  complete c d = congEquiv {x = present c} {y = present d} classification ∙ₑ
    Cubical.Foundations.Univalence.pathToEquiv (λ i → computes c i ≡ computes d i)

-- A scoped image can contain both separately linked programs, a proper
-- prefix of their interaction and evidence about the reached residual.
-- Readback of a conversion suffices to move the whole image.
module SavedScope {ℓ j} where
  import ResidentProtocol as RP
  import ScopedOperationSource as Lex
  import HandlerFrontier as HF
  open import Cubical.Foundations.Equiv using (invEq)
  open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)

  module At (S : RP.Signature ℓ ℓ ℓ) (Ticket : Type ℓ) {E}
    (B : Basis (RP.Signature.World S) Ticket E) {Γ} (γ : Dn.Model.Env (RP.Signature.World S) Ticket Γ)
    (A : RP.Signature.World S → Type ℓ) (w : RP.Signature.World S) (n : ℕ) where
    module P = RP.Protocol S
    module H = HF.Checkpoints S
    module R = Readback P.World Ticket B

    Link : O.Operation P.World → Type (ℓ-suc ℓ)
    Link op = Lex.Declaration.Method S op × Lex.Source (O.Extend S op) A w

    run : ∀ op → Link op → P.Program A w
    run op (m , client) = Lex.compile (Lex.declare op m client)

    Residual = Σ P.World (P.Program A)

    module Retain (Q : Residual → Type j) where
      Archive : O.Operation P.World → Type _
      Archive op = Σ[ link ∈ Link op ] Σ[ prefix ∈ H.Trace n (run op link) ]
        Q (H.after n (run op link) prefix)

      inspect : ∀ op → Archive op → Σ Residual Q
      inspect op (link , prefix , paid) = H.after n (run op link) prefix , paid

      Behavior : Type _
      Behavior = Σ[ t ∈ P.Program A w ] Σ[ u ∈ H.Trace n t ] Q (H.after n t u)

      forget-link : ∀ op → Archive op → Behavior
      forget-link op (link , u , proof) = run op link , u , proof

      observed-at-cut : Behavior → Σ Residual Q
      observed-at-cut (t , u , proof) = H.after n t u , proof

      observe-move : ∀ {a b} (p : a ≡ b) (s : Archive a) →
        forget-link a s ≡ forget-link b (subst Archive p s)
      observe-move p s i = forget-link (p i) (subst-filler Archive p s i)

      raw = λ (c : OpCode E Γ) → R.Raw.operation c γ
      on = λ (c : Presented E Γ) → R.Normal.operation (fst classification c) γ

      compare : (c : OpCode E Γ) → on (present c) ≡ raw c
      compare c = cong (λ v → R.Normal.operation v γ) (Canonical.computes c) ∙ R.sound c γ

      enter : ∀ c → Archive (raw c) → Archive (on (present c))
      enter c = subst Archive (sym (compare c))
      leave : ∀ c → Archive (on (present c)) → Archive (raw c)
      leave c = subst Archive (compare c)

      carry : ∀ {c d} → present c ≡ present d → Archive (raw c) → Archive (raw d)
      carry {c} {d} p s = leave d (subst (λ v → Archive (on v)) p (enter c s))

      whole-archive : ∀ {c d} (p : present c ≡ present d) (s : Archive (raw c)) →
        forget-link (raw c) s ≡ forget-link (raw d) (carry {c} {d} p s)
      whole-archive {c} {d} p s =
        observe-move (sym (compare c)) s ∙
        (λ i → forget-link (on (p i)) (subst-filler (λ v → Archive (on v)) p (enter c s) i)) ∙
        observe-move (compare d) (subst (λ v → Archive (on v)) p (enter c s))

      residual-evidence : ∀ {c d} (p : present c ≡ present d) (s : Archive (raw c)) →
        inspect (raw c) s ≡ inspect (raw d) (carry {c} {d} p s)
      residual-evidence {c} {d} p s = cong observed-at-cut (whole-archive {c} {d} p s)

      carry-id : ∀ c (s : Archive (raw c)) → carry {c} {c} refl s ≡ s
      carry-id c s = cong (leave c) (substRefl {B = λ v → Archive (on v)} {x = present c} (enter c s)) ∙
        Cubical.Foundations.Transport.substSubst⁻ Archive (compare c) s

      carry-compose : ∀ {c d e} (p : present c ≡ present d) (q : present d ≡ present e)
        (s : Archive (raw c)) → carry {c} {e} (p ∙ q) s ≡ carry {d} {e} q (carry {c} {d} p s)
      carry-compose {c} {d} {e} p q s = cong (leave e)
        (substComposite (λ v → Archive (on v)) p q (enter c s) ∙
         cong (subst (λ v → Archive (on v)) q) (sym (subst⁻Subst Archive (compare d) _)))

      by-readback : ∀ {c d} → normalize c ≡ normalize d → Archive (raw c) → Archive (raw d)
      by-readback {c} {d} e = carry {c} {d} (invEq (Canonical.complete c d) e)
