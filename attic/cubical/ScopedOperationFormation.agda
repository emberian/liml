{-# OPTIONS --cubical --safe --guardedness #-}
module ScopedOperationFormation where

open import Cubical.Foundations.Prelude hiding (Sub)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Base using (_×_)
import PureLambdaSyntax as L
import DependentInterfaceSyntax as DI
import DependentInterfaceNormalization as DN
import ScopedOperation as O
import ScopedOperationSource as Lex
import ResidentProtocol as RP

-- The pure source computes the declared successor in a world extended
-- first by the argument and then by the reply. Their dependent evidence
-- is in scope for both the reply family and the computation of its type.
module Author {ℓ} (S : RP.Signature ℓ ℓ ℓ) (Ticket : Type ℓ)
  (Answers : RP.Signature.World S → Ticket → Type ℓ) where

  module P = RP.Protocol S
  W = P.World
  module Lang = DI.Language W Ticket Answers
  module I = Lang.I
  module N = DN.Model W Ticket

  record Interface {Γ : L.Ctx} (Ω : I.Context Γ) : Type (ℓ-suc ℓ) where
    field
      input output : L.Ty
      Arg : I.Family Ω input
      form-arg : Lang.Form Ω Arg
      Reply : I.Family (I.extend Ω Arg) output
      form-reply : Lang.Form (I.extend Ω Arg) Reply

    Inputs = I.extend Ω Arg
    Replies = I.extend Inputs Reply
    field
      destination : I.Typed {Ω = Replies} (Lang.Name Replies)
      form-destination : Lang.Expr Replies (Lang.Name Replies) destination

  module Telescope {Γ} {Ω : I.Context Γ} (mount : W → I.World Ω) (spec : Interface Ω) where
    private module F = Interface spec
    private module R = N.At F.Replies (Lang.Name F.Replies)

    Arg : W → Type ℓ
    Arg w = Σ (I.D.Val F.input) (F.Arg (mount w))

    Reply : (w : W) → Arg w → Type ℓ
    Reply w x = Σ (I.D.Val F.output) (F.Reply (mount w , x))

    Destination : Type ℓ
    Destination = (w : W) (x : Arg w) → Reply w x → W

    start normal : Destination
    start w x r = fst (R.observe F.destination ((mount w , x) , r))
    normal w x r = fst (R.observe (R.emit (R.normalize F.destination)) ((mount w , x) , r))

    readback : start ≡ normal
    readback i w x r = fst (R.observes F.destination i ((mount w , x) , r))

    -- The contract can depend on the particular path to the actual end.
    -- It is an input to the declaration; arbitrary laws are not synthesized
    -- by normalizing the expression for the successor.
    Contract : Destination → Type (ℓ-suc ℓ)
    Contract d = (w : W) (x : Arg w) (r : Reply w x) (z : W) → d w x r ≡ z → Type ℓ

    operation : (d : Destination) → Contract d → O.Operation W
    O.Operation.Arg (operation d law) = Arg
    O.Operation.Reply (operation d law) = Reply
    O.Operation.next (operation d law) = d
    O.Operation.Law (operation d law) = law

    contract-route : ∀ {d d′} (e : d ≡ d′) (law : Contract d)
      (w : W) (x : Arg w) (r : Reply w x) (z : W) (p : d′ w x r ≡ z) →
      subst Contract e law w x r z p ≡ law w x r z ((λ i → e i w x r) ∙ p)
    contract-route {d} e law w x r z = J (λ d′ q → (p : d′ w x r ≡ z) →
      subst Contract q law w x r z p ≡ law w x r z ((λ i → q i w x r) ∙ p))
      (λ p → (λ i → substRefl {B = Contract} law i w x r z p) ∙
             cong (law w x r z) (lUnit p)) e

    module Formed (law : Contract start) where
      written normalized : O.Operation W
      written = operation start law
      normalized = operation normal (subst Contract readback law)

      same-interface : written ≡ normalized
      same-interface i = operation (readback i) (subst-filler Contract readback law i)

      law-at : (w : W) (x : Arg w) (r : Reply w x) (z : W) (p : normal w x r ≡ z) →
        O.Operation.Law normalized w x r z p ≡ law w x r z ((λ i → readback i w x r) ∙ p)
      law-at = contract-route readback law

      -- The reply and evidence at a fixed actual receiving cut are
      -- transported together. This equivalence includes their higher paths.
      answers : (w : W) (x : Arg w) (z : W) → O.atEnd written w x z ≃ O.atEnd normalized w x z
      answers w x z = pathToEquiv (λ i → O.atEnd (same-interface i) w x z)

      callers : (w : W) (x : Arg w) → O.View written w x ≃ O.View normalized w x
      callers w x = pathToEquiv (λ i → O.View (same-interface i) w x)

      module Install (A : W → Type ℓ) (w : W) where
        Package : O.Operation W → Type (ℓ-suc ℓ)
        Package op = Lex.Declaration.Method S op × Lex.Source (O.Extend S op) A w

        install : (op : O.Operation W) → Package op → Lex.Source S A w
        install op (method , client) = Lex.declare op method client

        relocate : Package written → Package normalized
        relocate = subst Package same-interface

        -- Normalize the interface on both sides of this independent link.
        -- The result is a path of source programs, hence also of whole runs.
        install-normal : (pkg : Package written) → install written pkg ≡ install normalized (relocate pkg)
        install-normal pkg i = install (same-interface i) (subst-filler Package same-interface pkg i)

        run-normal : (pkg : Package written) →
          Lex.compile (install written pkg) ≡ Lex.compile (install normalized (relocate pkg))
        run-normal pkg = cong Lex.compile (install-normal pkg)

        module Run (pkg : Package written) (ρ : P.Play (Lex.compile (install written pkg))) where
          reply-history = P.receipt-path refl (run-normal pkg) ρ
          final-cut = P.end-path refl (run-normal pkg) ρ
          result = P.value-path refl (run-normal pkg) ρ
