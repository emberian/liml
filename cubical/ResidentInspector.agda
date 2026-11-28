{-# OPTIONS --cubical --safe --guardedness #-}
module ResidentInspector where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool.Properties using (true≢false)
open import Cubical.Data.Empty.Base using (⊥)
import PresentedImage
import ResidentUniverse
import ResidentCodeFold
import ResidentLanguage
import QuotedResident

-- The upper source receives quoted lower syntax, checks whether either arm
-- can contain a demand, and requests a certificate exactly in that case.
module Inspector {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X)
                 {G : Type ℓ} (Γ : ResidentLanguage.Machine.Con X F gate G)
                 (x : G → X) (A : X → Type ℓ) where
  module Q = QuotedResident.Reflection X F gate
  Code = Q.Code x A
  Source = Q.M.Body Γ x A

  data Key : Type (ℓ-suc ℓ) where
    boot inbox rebuilt : Key
    audit : Code → Key

  Evidence : Key → Type (ℓ-suc ℓ)
  Evidence boot = Unit*
  Evidence inbox = Code
  Evidence rebuilt = Source
  Evidence (audit c) = Lift {j = ℓ-suc ℓ} (Q.containsDemand c ≡ true)

  -- At each request the warrant belongs to the current cut. In particular
  -- an audit after reconstruction carries the reconstructed source as its
  -- warrant, and a reply to audit c certifies that particular c.
  module U = ResidentLanguage.Machine Key Evidence (λ here q → here)

  module C = ResidentCodeFold.Compiler X F gate
  module Target = C.Target Key Evidence
  module Fold = Target.Audit

  ClosedFlag = U.Closure (λ (_ : Fold.D) → U.Flag)

  Start = Σ (Unit* {ℓ-suc ℓ}) (λ _ → Key)
  Grant = Σ Start (λ g → Evidence (snd g))
  In = Σ Grant (λ _ → Key)
  Out = Σ In (λ _ → Key)

  Report : Out → Type (ℓ-suc ℓ)
  Report g = Σ ClosedFlag (λ _ → Σ Key (λ _ → Evidence (snd g)))

  Bindings = Σ Out (λ g → Evidence (snd (fst g)) → Report g)

  bindings : U.Con Bindings
  bindings = U.extend (U.extend (U.extend (U.extend (U.extend U.empty U.name) (U.evidence U.top)) U.name) U.name)
    (U.piT (U.evidence (U.inst U.top U.wk))
        (U.sigmaT (U.codeT U.empty U.boolT) (U.sigmaT U.name (U.evidence (U.inst (U.inst (U.inst U.top U.wk) U.wk) U.wk)))))

  here : Bindings → Key
  here g = snd (fst (fst (fst (fst g))))

  hereT : U.Tm Bindings (λ _ → Key) here
  hereT = U.inst (U.inst (U.inst (U.inst U.top U.wk) U.wk) U.wk) U.wk

  grantT : U.Tm Bindings (λ g → Evidence (here g)) (λ g → snd (fst (fst (fst g))))
  grantT = U.inst (U.inst (U.inst U.top U.wk) U.wk) U.wk

  readKeyT : U.Tm Bindings (λ _ → Key) (λ g → snd (fst (fst g)))
  readKeyT = U.inst (U.inst U.top U.wk) U.wk

  Read = Σ Bindings (λ g → Evidence (snd (fst (fst g))))

  dest : Read → Key
  dest z = snd (fst (fst z))

  destT : U.Tm Read (λ _ → Key) dest
  destT = U.inst (U.inst U.top U.wk) U.wk

  reportT : U.Tm Read (λ z → Report (fst (fst z))) (λ z → snd (fst z) (snd z))
  reportT = U.app (U.inst U.top U.wk) U.top

  flagT = U.splice (U.first reportT) U.forget
  auditT = U.first (U.second reportT)
  sourceT = U.second (U.second reportT)

  afterRead : U.Con Read
  afterRead = U.extend bindings (U.evidence readKeyT)

  arm : Bool → U.Body afterRead dest Evidence
  arm false = U.finish sourceT
  arm true = U.demand auditT sourceT (U.inst destT U.wk) (U.finish (U.inst sourceT U.wk))

  inspector : U.Body bindings here Evidence
  inspector = U.demand readKeyT grantT destT (U.choose flagT arm)

  image : U.Image bindings Evidence
  image = U.archive here hereT (U.evidence U.top) inspector

  -- Installation specializes the constructor fold into boxed upper source.
  -- The upper resident splices that closure before choosing a branch.
  -- The typed decoder for the reconstructed result is an installed binding.
  install : Bindings
  install = ((((tt* , boot) , tt*) , inbox) , rebuilt) ,
            λ c → U.meaning (Fold.image {D′ = Fold.D} c) tt* , audit c , Q.readBody Γ c

  flag : Code → Bool
  flag c = lower (U.meaning flagT (install , c))

  flag-correct : (c : Code) → flag c ≡ Q.containsDemand c
  flag-correct c = cong lower (Fold.splice-correct c)

  keys : ∀ {D Δ y B} (b : U.Body {D} Δ y B) (d : D) → U.Run b d → List Key
  keys (U.finish _) d ρ = []
  keys (U.choose test arms) d ρ = keys (arms (lower (U.meaning test d))) d ρ
  keys (U.demand k w r b) d (v , ρ) = U.meaning k d ∷ keys b (d , v) ρ

  schedule : Bool → Code → List Key
  schedule false c = []
  schedule true c = audit c ∷ []

  arm-trace : (b : Bool) (c : Code) (ρ : U.Run (arm b) (install , c)) →
    keys (arm b) (install , c) ρ ≡ schedule b c
  arm-trace false c ρ = refl
  arm-trace true c ρ = refl

  trace : (ρ : U.Run inspector install) →
    keys inspector install ρ ≡ inbox ∷ schedule (Q.containsDemand (fst ρ)) (fst ρ)
  trace (c , tail) = cong (inbox ∷_) (arm-trace (flag c) c tail ∙ cong (λ b → schedule b c) (flag-correct c))

  Outcome = Σ Key Evidence

  output : ∀ {D Δ y} (b : U.Body {D} Δ y Evidence) (d : D) → U.Run b d → Outcome
  output b d ρ = U.stop b d ρ , U.result b d ρ

  arm-output : (b : Bool) (c : Code) (ρ : U.Run (arm b) (install , c)) →
    output (arm b) (install , c) ρ ≡ (rebuilt , Q.readBody Γ c)
  arm-output false c ρ = refl
  arm-output true c ρ = refl

  returned : (ρ : U.Run inspector install) →
    output inspector install ρ ≡ (rebuilt , Q.readBody Γ (fst ρ))
  returned (c , tail) = arm-output (flag c) c tail

  -- Supply the audit certificate when its request exists. This proves a
  -- well-typed inspection can finish for every input, including open code.
  certify : (b : Bool) (c : Code) → b ≡ Q.containsDemand c → U.Run (arm b) (install , c)
  certify false c p = tt*
  certify true c p = lift (sym p) , tt*

  inspect : (c : Code) → U.Run inspector install
  inspect c = c , certify (flag c) c (flag-correct c)

  recovered : (b : Source) → output inspector install (inspect (Q.quoteBody b)) ≡ (rebuilt , b)
  recovered b = returned (inspect (Q.quoteBody b)) ∙ cong (rebuilt ,_) (Q.body-roundtrip b)

  module P = PresentedImage.At X F gate
  module S = P.Scope Γ x A

  -- At the presented layer a vat can instead ask for the interactions of
  -- an actual play. Each entry carries the old cut, command (including its
  -- warrant and route) and this command's dependently typed reply.
  Event = Σ X (λ at → Σ (Q.M.P.Command at) (Q.M.P.Answer at))

  events : ∀ {at} (p : Q.M.P.Program A at) → Q.M.P.Play p → List Event
  events (Q.M.P.ret _) ρ = []
  events {at} (Q.M.P.call cmd k) (v , tail) = (at , cmd , v) ∷ events (k v) tail

  playAt : (g : G) → S.Form → Type ℓ
  playAt g z = Q.M.P.Play (S.execute z g)

  history : (g : G) (z : S.Form) → playAt g z → List Event
  history g z = events (S.execute z g)

  node-history : (g : G) (b : Source) (ρ : Q.M.Run b g) →
    history g (S.node b) (Q.M.encode b g ρ) ≡ events (Q.M.denote b g) (Q.M.encode b g ρ)
  node-history g b ρ = refl

  history-path : (g : G) {z w : S.Form} (p : z ≡ w) {r : playAt g z} {s : playAt g w} →
    PathP (λ i → playAt g (p i)) r s → history g z r ≡ history g w s
  history-path g p receipt i = history g (p i) (receipt i)

  -- An intensional audit can distinguish two authored programs that the
  -- lower calculus connects by a single beta edge. A quotient-level
  -- auditor would have to preserve that edge in the discrete booleans.
  module Dormant {v : (g : G) → A (x g)} (t : Q.M.Tm G (λ g → A (x g)) v)
                 (hidden : Source) (has : Q.containsDemand (Q.quoteBody hidden) ≡ true) where
    leaf = Q.M.finish {Γ = Γ} {x = x} {A = A} t
    authored = S.branch Q.M.trueT leaf hidden

    contraction : S.node authored ≡ S.node leaf
    contraction = S.edge (S.β-true leaf hidden)

    audit-trace : keys inspector install (inspect (Q.quoteBody authored)) ≡
                  inbox ∷ audit (Q.quoteBody authored) ∷ []
    audit-trace = trace (inspect (Q.quoteBody authored)) ∙
                  cong (λ b → inbox ∷ schedule b (Q.quoteBody authored)) has

    leaf-trace : keys inspector install (inspect (Q.quoteBody leaf)) ≡ inbox ∷ []
    leaf-trace = refl

    no-descent : (observe : S.Form → Bool) →
      ((b : Source) → observe (S.node b) ≡ Q.containsDemand (Q.quoteBody b)) → ⊥
    no-descent observe agrees = true≢false
      (sym has ∙ sym (agrees authored) ∙ cong observe contraction ∙ agrees leaf)

-- In the existing two-level catalogue machine even the account held in
-- the initial scope can be returned immediately. An authored program can
-- therefore put the entire catalogue lookup in its dormant arm.
module Catalogue {ℓ : Level} (Atom : Type ℓ) (Meaning : Atom → Type ℓ) where
  module H = ResidentUniverse.Hierarchy Atom Meaning
  module I = Inspector H.UpperAtom H.decodeAtom (λ x q → x) H.bindings H.cut H.decodeAtom
  module Example = I.Dormant H.warrantT H.fetch refl
