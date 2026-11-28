{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationHosting where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_; invEquiv; idEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-assoc-≃; Σ-cong-equiv-snd; Σ≡Prop)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ; isOfHLevelPathP')
open import Cubical.Data.Sum.Base using (inr)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
open import Cubical.Data.Bool using (Bool; true; false; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
import ResidentProtocol as RP
import ReflectedProgram
import AuthoredHandler
import ScopedOperation as O
import ScopedOperationSource as Lex
import ScopedClientProbe

-- A private-to-public decoder adds a pure return. For a dependent
-- observation, expose the original body receipts, including every internal
-- question, and apply the observation to the decoded result at the actual
-- end of that receipt. This retains distinctions among proofs in the result.
module Decoding {m} (S : RP.Signature m m m) where
  module P = RP.Protocol S
  open P using (World; Program; Play; end; value)

  module For {A B : World → Type m} (d : (z : World) → A z → B z) where
    publish : ∀ {x} → Program A x → Program B x
    publish p = P.bind p (λ z u → P.ret (d z u))

    selected : ∀ {q x} (Q : (z : World) → B z → Type q) (p : Program A x) →
      (Σ[ ρ ∈ Play (publish p) ] Q (end (publish p) ρ) (value (publish p) ρ))
      ≃ (Σ[ ρ ∈ Play p ] Q (end p ρ) (d (end p ρ) (value p ρ)))
    selected Q (P.ret v) = idEquiv _
    selected Q (P.call o k) =
      Σ-assoc-≃ ∙ₑ Σ-cong-equiv-snd (λ v → selected Q (k v)) ∙ₑ invEquiv Σ-assoc-≃

module Hosting {s m} (Atom : Type s) (Edge : Atom → Atom → Type s)
  (X : Type m) (F : X → Type m) (gate : X → X → X)
  (name : Atom → X) (edge : ∀ a b → Edge a b → name a ≡ name b) (op : O.Operation X) where

  module Code = ReflectedProgram.Hosting Atom Edge X F gate name edge
  module P = Code.P
  module Local = O.One Code.M.signature op
  module Decl = O.Operation op

  -- Only the locally declared operation is supplied by these closures.
  -- The inherited instructions of the base signature may contain arbitrary
  -- routes and are forwarded by Local.close.
  declared : RP.Signature m m m
  RP.Signature.World declared = X
  RP.Signature.Command declared = Decl.Arg
  RP.Signature.Answer declared = O.View op
  RP.Signature.next declared w a (z , r , p , law) = Decl.next w a r

  module AH = AuthoredHandler.At Atom Edge X F gate name edge declared (λ w z → w ≡ z)

  module ABI (Result : (w : X) → Decl.Arg w → X → Type m) where
    Source = (w : X) (a : Decl.Arg w) → Code.Closure (Result w a) w
    Decoder = (w : X) (a : Decl.Arg w) (z : X) → Result w a z → O.atEnd op w a z

    module Install (body : Source) (decode : Decoder) where
      module Publish (w : X) (a : Decl.Arg w) = Decoding.For Code.M.signature (decode w a)

      method : Local.Method
      method w a = Publish.publish w a (Code.meaning (body w a))

      install : ∀ {ℓ} {A : X → Type ℓ} {w} → Local.E.Program A w → P.Program A w
      install = Local.close method

      declare : ∀ {A : X → Type m} {w} →
        Lex.Source (O.Extend Code.M.signature op) A w → Lex.Source Code.M.signature A w
      declare client = Lex.declare op (λ w a → Lex.from-program (method w a)) client

      compile-declaration : ∀ {A : X → Type m} {w} (client : Lex.Source (O.Extend Code.M.signature op) A w) →
        Lex.compile (declare client) ≡ install (Lex.compile client)
      compile-declaration client = cong (λ f → Local.close f (Lex.compile client))
        (funExt λ w → funExt λ a → Lex.compile-program (method w a))

      module Test = ScopedClientProbe.Test Code.M.signature op

      -- A single authored call per admissible input recovers its entire
      -- installed body as a protocol tree. The test client keeps its return
      -- proof across the clock change, even when that path is a loop.
      recovers-method : (w : X) (a : Decl.Arg w) →
        Lex.compile (declare (Test.probe w a)) ≡ method w a
      recovers-method w a = compile-declaration (Test.probe w a) ∙ Test.call-returns-method method w a

      -- The observer sees the chosen public reply, the particular clock
      -- path to the actual end, and the proof of the declared law there.
      observes : ∀ {q} (w : X) (a : Decl.Arg w) (Q : O.View op w a → Type q) →
        (Σ[ ρ ∈ P.Play (method w a) ] Q (P.end (method w a) ρ , P.value (method w a) ρ)) ≃
        (Σ[ ρ ∈ P.Play (Code.meaning (body w a)) ]
          let p = Code.meaning (body w a)
          in Q (P.end p ρ , decode w a (P.end p ρ) (P.value p ρ)))
      observes w a Q = Publish.selected w a (λ z v → Q (z , v)) (Code.meaning (body w a))

      -- A client may consume the law and clock to choose its next request.
      -- Its entire play splits into the authored closure's private receipt
      -- and the continuation selected by decoding exactly that receipt.
      caller-plays : ∀ {ℓ} {A : X → Type ℓ} (w : X) (a : Decl.Arg w)
        (k : (v : O.View op w a) → Local.E.Program A (Local.E.next w (inr a) v)) →
        P.Play (install (Local.E.call (inr a) k)) ≃
        (Σ[ ρ ∈ P.Play (Code.meaning (body w a)) ]
          let p = Code.meaning (body w a)
              z = P.end p ρ
              rr = decode w a z (P.value p ρ)
          in P.Play (P.move (fst (snd rr)) (install (k (z , rr)))))
      caller-plays w a k = P.sequence-equiv (λ z rr → P.move (fst (snd rr)) (install (k (z , rr))))
        (method w a) ∙ₑ observes w a (λ { (z , rr) → P.Play (P.move (fst (snd rr)) (install (k (z , rr)))) })

      -- AuthoredHandler's state is the line from the declared successor
      -- to the running vat. Seed it with the exact same line advertised
      -- in the operation's visible result.
      expose : ∀ w a z → O.atEnd op w a z → AH.I.AnswerAt w a z
      expose w a z rr = (z , rr) , fst (snd rr)

      module Probes = AH.ABI Result (λ w a z v → expose w a z (decode w a z v))

      package : Probes.Package
      package w z p a = subst (Code.Closure (Result w a)) p (body w a)

      probes-install : (host : AH.I.Interpreter) →
        Probes.method package ≡ AH.I.extract host → AH.I.SameRuns (AH.I.compile (Probes.method package)) host
      probes-install host eq = snd (Probes.from-probes host (package , eq))

      install-probes : (host : AH.I.Interpreter) →
        AH.I.SameRuns (AH.I.compile (Probes.method package)) host → Probes.method package ≡ AH.I.extract host
      install-probes host agree = snd (Probes.to-probes host (package , agree))

      same-start : (w : X) (a : Decl.Arg w) →
        Probes.method package w w refl a ≡ P.bind (method w a) (λ z r → P.ret (expose w a z r))
      same-start w a =
        cong (λ c → P.bind (Code.meaning c) (λ z v → P.ret (expose w a z (decode w a z v))))
             (substRefl {B = Code.Closure (Result w a)} (body w a))
        ∙ sym (P.bind-assoc (Code.meaning (body w a))
                  (λ z v → P.ret (decode w a z v)) (λ z rr → P.ret (expose w a z rr)))

    module Certification (body : Source)
      (read : ∀ w a z → Result w a z → Decl.Reply w a)
      (anchor : ∀ w a z v → Decl.next w a (read w a z v) ≡ z) where
      Private : (w : X) → Decl.Arg w → Type m
      Private w a = Σ X (Result w a)

      Policy : ∀ w a → Private w a → Type m
      Policy w a (z , v) = Decl.Law w a (read w a z v) z (anchor w a z v)

      actual : ∀ w a → P.Play (Code.meaning (body w a)) → Private w a
      actual w a ρ = let p = Code.meaning (body w a) in P.end p ρ , P.value p ρ

      All = ∀ w a u → Policy w a u
      Returned = ∀ w a ρ → Policy w a (actual w a ρ)

      certify : All → Decoder
      certify law w a z v = read w a z v , anchor w a z v , law w a (z , v)

      restrict : All → Returned
      restrict law w a ρ = law w a (actual w a ρ)

      -- Reconstruct a total policy proof when the caller supplies an
      -- actual realizing run and endpoint equality for each private result.
      Coverage = ∀ w a u → Σ[ ρ ∈ P.Play (Code.meaning (body w a)) ] actual w a ρ ≡ u

      extend : Coverage → Returned → All
      extend cover law w a u = subst (Policy w a) (snd (cover w a u)) (law w a (fst (cover w a u)))

      -- Giving a proof on each returned receipt can distinguish histories
      -- that have the same private output. A total decoder has to agree
      -- after transporting along every path between their actual outputs.
      Consistent : Returned → Type m
      Consistent h = ∀ w a ρ τ (p : actual w a ρ ≡ actual w a τ) →
        PathP (λ i → Policy w a (p i)) (h w a ρ) (h w a τ)

      coherent : (h : All) → Consistent (restrict h)
      coherent h w a ρ τ p i = h w a (p i)

      recover-law : (cover : Coverage) (h : All) → extend cover (restrict h) ≡ h
      recover-law cover h = funExt λ w → funExt λ a → funExt λ u →
        fromPathP {A = λ i → Policy w a (snd (cover w a u) i)}
          (λ i → h w a (snd (cover w a u) i))

      recover-returns : (cover : Coverage) (h : Returned) → Consistent h → restrict (extend cover h) ≡ h
      recover-returns cover h good = funExt λ w → funExt λ a → funExt λ ρ →
        let tr = cover w a (actual w a ρ)
        in fromPathP {A = λ i → Policy w a (snd tr i)} (good w a (fst tr) ρ (snd tr))

      -- Set-valued laws can contain distinct certifications. Setness is
      -- needed here to identify the proofs of descent, not the supplied laws.
      descent : Coverage → (∀ w a u → isSet (Policy w a u)) →
        All ≃ Σ Returned Consistent
      descent cover set = isoToEquiv (iso
        (λ h → restrict h , coherent h)
        (λ d → extend cover (fst d))
        (λ { (h , good) → Σ≡Prop consistency-prop (recover-returns cover h good) })
        (recover-law cover))
        where
        consistency-prop : (h : Returned) → isProp (Consistent h)
        consistency-prop h = isPropΠ λ w → isPropΠ λ a → isPropΠ λ ρ → isPropΠ λ τ →
          isPropΠ λ p → isOfHLevelPathP' 1 (set w a (actual w a τ)) _ _

  -- Independent authors may choose different private result families and
  -- different reflected source closures. Compare the compiler output for
  -- one complete public probe per input. Agreement of these suffices for
  -- the compiler output of every independently authored lexical client.
  module Compare {R T : (w : X) → Decl.Arg w → X → Type m}
    (l : ABI.Source R) (d : ABI.Decoder R) (r : ABI.Source T) (f : ABI.Decoder T) where
    module L = ABI.Install R l d
    module H = ABI.Install T r f

    probes-suffice :
      (∀ w a → Lex.compile (L.declare (L.Test.probe w a)) ≡ Lex.compile (H.declare (L.Test.probe w a))) →
      ∀ {A : X → Type m} {w} (client : Lex.Source (O.Extend Code.M.signature op) A w) →
        Lex.compile (L.declare client) ≡ Lex.compile (H.declare client)
    probes-suffice agrees client =
      L.compile-declaration client ∙ cong (λ method → Local.close method (Lex.compile client)) installed
      ∙ sym (H.compile-declaration client)
      where
      installed : L.method ≡ H.method
      installed = funExt λ w → funExt λ a →
        sym (L.recovers-method w a) ∙ agrees w a ∙ H.recovers-method w a

-- A generated closed term can return only true while its ABI has both
-- Boolean private results. Under the fixed readout, a claim about every
-- completed run cannot supply a total certificate for publication.
module LiteralCoverage where
  op : O.Operation Unit
  O.Operation.Arg op _ = Unit
  O.Operation.Reply op _ _ = Bool
  O.Operation.next op _ _ _ = tt
  O.Operation.Law op _ _ b _ _ = b ≡ true

  module H = Hosting Unit (λ _ _ → Unit) Unit (λ _ → Unit) (λ _ _ → tt)
    (λ _ → tt) (λ _ _ _ → refl) op
  module C = H.Code
  module S = C.S
  module A = H.ABI (λ _ _ _ → Lift {j = ℓ-zero} Bool)

  body : A.Source
  body tt tt = C.close (S.done {Γ = S.empty} {x = S.atom tt} {a = S.bool (S.names S.empty)}
                         (S.inst (S.bit true) (S.plug (S.atom tt)))) tt*

  module Cert = A.Certification body (λ _ _ _ v → lower v) (λ { _ _ tt v → refl })

  every-receipt : Cert.Returned
  every-receipt tt tt ρ = refl

  no-total-law : Cert.All → ⊥
  no-total-law all = false≢true (all tt tt (tt , lift false))

  missing-result : Cert.Coverage → ⊥
  missing-result cover = no-total-law (Cert.extend cover every-receipt)
