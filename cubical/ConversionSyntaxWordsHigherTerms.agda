{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsHigherTerms where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.Sigma.Base using (_×_)
open import ConversionSyntaxWordsHigherAddress using (Ref)
open import ConversionSyntaxWordsHigher using (Code; halt; invoke; test; join)
import ConversionLambda
import ConversionLambdaInterpretation
import ConversionLambdaNormal
import ConversionLambdaSoundness

-- These are the two ground types of conversionFunction. Arrow types
-- use the same typed syntax and normalization proof as the lambda calculus.
data Base : Type₀ where address script : Base

module For (Op : Type₀) where
  open ConversionLambda.Over Base public using (Sort; ground; _⇒_; Ctx; ε; _▻_; Var; vz; vs; top; pop; splitVar)

  Address Script : Sort
  Address = ground address
  Script = ground script

  data Constant : Sort → Type₀ where
    refC : Ref → Constant Address
    codeC : Code Op → Constant Script
    actionC : Op → Constant (Address ⇒ Script)
    seqC : Constant (Script ⇒ Script ⇒ Script)
    caseC : ℕ → ℕ → Constant (Address ⇒ Script ⇒ Script ⇒ Script)

  -- The special forms each take a computed address or script, just as
  -- FCDo, FCSeq and FCIf do. Applications of them can live under lambdas.
  data Expr (Γ : Ctx) : Sort → Type₀ where
    varT : ∀ {A} → Var Γ A → Expr Γ A
    lamT : ∀ {A B} → Expr (Γ ▻ A) B → Expr Γ (A ⇒ B)
    appT : ∀ {A B} → Expr Γ (A ⇒ B) → Expr Γ A → Expr Γ B
    addrT : Ref → Expr Γ Address
    codeT : Code Op → Expr Γ Script
    actT : Expr Γ Address → Op → Expr Γ Script
    seqT : Expr Γ Script → Expr Γ Script → Expr Γ Script
    ifT : Expr Γ Address → ℕ → ℕ → Expr Γ Script → Expr Γ Script → Expr Γ Script

  module L = ConversionLambda.Over.Language Base Constant
    using (Term; var; con; lam; app; _≈_; embed)
  module N = ConversionLambdaNormal.For Base Constant using (nf)
  private module S = ConversionLambdaSoundness.For Base Constant using (normalizes; readback-complete)
  private module I = ConversionLambdaInterpretation.For Base Constant

  elaborate : ∀ {Γ A} → Expr Γ A → L.Term Γ A
  elaborate (varT v) = L.var v
  elaborate (lamT b) = L.lam (elaborate b)
  elaborate (appT f x) = L.app (elaborate f) (elaborate x)
  elaborate (addrT r) = L.con (refC r)
  elaborate (codeT p) = L.con (codeC p)
  elaborate (actT a op) = L.app (L.con (actionC op)) (elaborate a)
  elaborate (seqT p q) = L.app (L.app (L.con seqC) (elaborate p)) (elaborate q)
  elaborate (ifT a ix n t f) = L.app (L.app (L.app (L.con (caseC ix n)) (elaborate a)) (elaborate t)) (elaborate f)

  carrier : Base → Type₀
  carrier address = Ref
  carrier script = Code Op

  ValueAt = I.Val carrier
  Env = I.Env carrier

  meaning : ∀ {A} → Constant A → ValueAt A
  meaning (refC r) = r
  meaning (codeC p) = p
  meaning (actionC op) r = invoke r op halt
  meaning seqC = join
  meaning (caseC ix n) r = test r ix n

  module Model = I.Model carrier meaning using (eval; invariant)

  evaluate : ∀ {Γ A} → Expr Γ A → Env Γ → ValueAt A
  evaluate t = Model.eval (elaborate t)

  -- At script type this is a path of symbolic trees, before addresses
  -- are linked to a live history. At arrow type it is a path of functions.
  normal-code : ∀ {Γ A} (t : Expr Γ A) (ρ : Env Γ) →
    Model.eval (L.embed (N.nf (elaborate t))) ρ ≡ evaluate t ρ
  normal-code t ρ = sym (Model.invariant (S.normalizes (elaborate t)) ρ)

  same-readback : ∀ {Γ A} (t u : Expr Γ A) → N.nf (elaborate t) ≡ N.nf (elaborate u) →
    (ρ : Env Γ) → evaluate t ρ ≡ evaluate u ρ
  same-readback t u h = Model.invariant (S.readback-complete (elaborate t) (elaborate u) h)

  -- The stored representation of an arrow is the open body together
  -- with the environment at lambda creation, including earlier closures.
  mutual
    data Stored : Sort → Type₀ where
      treeV : Code Op → Stored Script
      refV : Ref → Stored Address
      closure : ∀ {Γ A B} → Expr (Γ ▻ A) B → Store Γ → Stored (A ⇒ B)

    data Store : Ctx → Type₀ where
      nil : Store ε
      push : ∀ {Γ A} → Store Γ → Stored A → Store (Γ ▻ A)

  lookupV : ∀ {Γ A} → Var Γ A → Store Γ → Stored A
  lookupV () nil
  lookupV v (push ρ a) = splitVar (λ {B} _ → Stored B) a (λ w → lookupV w ρ) v

  mutual
    readV : ∀ {A} → Stored A → ValueAt A
    readV (treeV t) = t
    readV (refV r) = r
    readV (closure b ρ) a = evaluate b (readStore ρ , a)

    readStore : ∀ {Γ} → Store Γ → Env Γ
    readStore nil = tt*
    readStore (push ρ a) = readStore ρ , readV a

  private
    lookup-read : ∀ {Γ A} (v : Var Γ A) (ρ : Store Γ) →
      I.lookup carrier v (readStore ρ) ≡ readV (lookupV v ρ)
    lookup-read () nil
    lookup-read v (push ρ a) = splitVar
      (λ w → I.lookup carrier w (readStore ρ , readV a) ≡ readV (lookupV w (push ρ a)))
      refl (λ w → lookup-read w ρ) v

  mutual
    data Runs {Γ} (ρ : Store Γ) : ∀ {A} → Expr Γ A → Stored A → Type₀ where
      varR : ∀ {A} (v : Var Γ A) → Runs ρ (varT v) (lookupV v ρ)
      lamR : ∀ {A B} (b : Expr (Γ ▻ A) B) → Runs ρ (lamT b) (closure b ρ)
      appR : ∀ {A B} {f : Expr Γ (A ⇒ B)} {a : Expr Γ A} {fn arg res} →
        Runs ρ f fn → Runs ρ a arg → Calls fn arg res → Runs ρ (appT f a) res
      addrR : ∀ r → Runs ρ (addrT r) (refV r)
      codeR : ∀ p → Runs ρ (codeT p) (treeV p)
      actR : ∀ {a r} (op : Op) → Runs ρ a (refV r) → Runs ρ (actT a op) (treeV (invoke r op halt))
      seqR : ∀ {t u p q} → Runs ρ t (treeV p) → Runs ρ u (treeV q) → Runs ρ (seqT t u) (treeV (join p q))
      ifR : ∀ {a t u r p q} (ix n : ℕ) →
        Runs ρ a (refV r) → Runs ρ t (treeV p) → Runs ρ u (treeV q) →
        Runs ρ (ifT a ix n t u) (treeV (test r ix n p q))

    data Calls : ∀ {A B} → Stored (A ⇒ B) → Stored A → Stored B → Type₀ where
      enter : ∀ {Γ A B} {b : Expr (Γ ▻ A) B} {captured : Store Γ} {arg res} →
        Runs (push captured arg) b res → Calls (closure b captured) arg res

  mutual
    runs-sound : ∀ {Γ A} {ρ : Store Γ} {t : Expr Γ A} {v} →
      Runs ρ t v → evaluate t (readStore ρ) ≡ readV v
    runs-sound {ρ = ρ} (varR v) = lookup-read v ρ
    runs-sound (lamR _) = refl
    runs-sound (appR f a run) = (λ i → runs-sound f i (runs-sound a i)) ∙ calls-sound run
    runs-sound (addrR _) = refl
    runs-sound (codeR _) = refl
    runs-sound (actR op h) i = invoke (runs-sound h i) op halt
    runs-sound (seqR p q) i = join (runs-sound p i) (runs-sound q i)
    runs-sound (ifR ix n a p q) i = test (runs-sound a i) ix n (runs-sound p i) (runs-sound q i)

    calls-sound : ∀ {A B} {f : Stored (A ⇒ B)} {a v} →
      Calls f a v → readV f (readV a) ≡ readV v
    calls-sound (enter body) = runs-sound body

  normal-run : ∀ {Γ A} {t : Expr Γ A} {ρ : Store Γ} {v} → Runs ρ t v →
    Model.eval (L.embed (N.nf (elaborate t))) (readStore ρ) ≡ readV v
  normal-run {t = t} {ρ} d = normal-code t (readStore ρ) ∙ runs-sound d

  -- At a ground type a usable result exposes its constructor. At function
  -- type it supplies a terminating closure call for every usable argument.
  private
    Good : (A : Sort) → Stored A → Type₀
    Good (ground address) v = Σ[ r ∈ Ref ] (v ≡ refV r)
    Good (ground script) v = Σ[ c ∈ Code Op ] (v ≡ treeV c)
    Good (A ⇒ B) f = (a : Stored A) → Good A a →
      Σ[ b ∈ Stored B ] (Calls f a b × Good B b)

    GoodStore : ∀ {Γ} → Store Γ → Type₀
    GoodStore nil = Unit*
    GoodStore (push ρ a) = GoodStore ρ × Good _ a

    good-lookup : ∀ {Γ A} (x : Var Γ A) (ρ : Store Γ) → GoodStore ρ →
      Good A (lookupV x ρ)
    good-lookup () nil g
    good-lookup v (push ρ a) g = splitVar (λ {B} w → Good B (lookupV w (push ρ a)))
      (snd g) (λ w → good-lookup w ρ (fst g)) v

    Result : ∀ {Γ A} (ρ : Store Γ) (t : Expr Γ A) → Type₀
    Result {A = A} ρ t = Σ[ v ∈ Stored A ] (Runs ρ t v × Good A v)

    as-ref : ∀ {Γ} {ρ : Store Γ} {e : Expr Γ Address} → Result ρ e →
      Σ[ r ∈ Ref ] Runs ρ e (refV r)
    as-ref {ρ = ρ} {e} (v , ev , r , p) = r , subst (Runs ρ e) p ev

    as-code : ∀ {Γ} {ρ : Store Γ} {e : Expr Γ Script} → Result ρ e →
      Σ[ c ∈ Code Op ] Runs ρ e (treeV c)
    as-code {ρ = ρ} {e} (v , ev , c , p) = c , subst (Runs ρ e) p ev

    fundamental : ∀ {Γ A} (t : Expr Γ A) (ρ : Store Γ) → GoodStore ρ → Result ρ t
    fundamental (varT x) ρ g = lookupV x ρ , varR x , good-lookup x ρ g
    fundamental (lamT b) ρ g = closure b ρ , lamR b , λ a ga →
      let v , ev , gv = fundamental b (push ρ a) (g , ga)
      in v , enter ev , gv
    fundamental (appT f x) ρ g =
      let fn , rf , gf = fundamental f ρ g
          a , ra , ga = fundamental x ρ g
          v , called , gv = gf a ga
      in v , appR rf ra called , gv
    fundamental (addrT r) ρ g = refV r , addrR r , r , refl
    fundamental (codeT c) ρ g = treeV c , codeR c , c , refl
    fundamental (actT e op) ρ g =
      let r , er = as-ref (fundamental e ρ g)
      in treeV (invoke r op halt) , actR op er , invoke r op halt , refl
    fundamental (seqT e f) ρ g =
      let a , ea = as-code (fundamental e ρ g)
          b , eb = as-code (fundamental f ρ g)
      in treeV (join a b) , seqR ea eb , join a b , refl
    fundamental (ifT e i n a b) ρ g =
      let r , er = as-ref (fundamental e ρ g)
          p , ep = as-code (fundamental a ρ g)
          q , eq = as-code (fundamental b ρ g)
      in treeV (test r i n p q) , ifR i n er ep eq , test r i n p q , refl

    -- Captured stores are inductive data, so this descent terminates even
    -- when several nested closures occur in a lexical environment.
    mutual
      stored-good : ∀ {A} (v : Stored A) → Good A v
      stored-good (treeV c) = c , refl
      stored-good (refV r) = r , refl
      stored-good (closure b ρ) a ga =
        let v , ev , gv = fundamental b (push ρ a) (store-good ρ , ga)
        in v , enter ev , gv

      store-good : ∀ {Γ} (ρ : Store Γ) → GoodStore ρ
      store-good nil = tt*
      store-good (push ρ a) = store-good ρ , stored-good a

  total : ∀ {Γ A} (t : Expr Γ A) (ρ : Store Γ) → Σ[ v ∈ Stored A ] Runs ρ t v
  total t ρ = let v , ev , _ = fundamental t ρ (store-good ρ) in v , ev

  call-total : ∀ {A B} (f : Stored (A ⇒ B)) (a : Stored A) →
    Σ[ b ∈ Stored B ] Calls f a b
  call-total f a = let v , called , _ = stored-good f a (stored-good a) in v , called

  -- Recover an actual script and its closure evaluation. Conversely any
  -- tree equal to the term's mathematical interpretation has such a run.
  assemble-total : ∀ {Γ} (t : Expr Γ Script) (ρ : Store Γ) →
    Σ[ c ∈ Code Op ] Runs ρ t (treeV c)
  assemble-total t ρ = as-code (fundamental t ρ (store-good ρ))

  ground-complete : ∀ {Γ} (t : Expr Γ Script) (ρ : Store Γ) (c : Code Op) →
    evaluate t (readStore ρ) ≡ c → Runs ρ t (treeV c)
  ground-complete t ρ c p = subst (λ out → Runs ρ t (treeV out))
    (sym (runs-sound (snd run)) ∙ p) (snd run)
    where run = assemble-total t ρ
