{-# OPTIONS --cubical --safe --guardedness #-}
module DependentInterfaceSyntax where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (Unit*)
import PureLambdaNormal as L
import DependentInterface
import DependentInterfaceNormalization

module Language {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module I = DependentInterface.Model Key Ticket
  private module N = DependentInterfaceNormalization.Model Key Ticket

  Name : ∀ {Γ} (Ω : I.Context Γ) → I.Family Ω L.key
  Name Ω γ k = Unit*

  Reply : ∀ {Γ} (Ω : I.Context Γ) → I.Typed {Ω = Ω} (Name Ω) → I.Family Ω L.ticket
  Reply Ω k γ r = Answers (I.D.eval (fst k) (I.env Ω γ)) r

  private variable
    Γ : L.Ctx
    Ω : I.Context Γ
    a b : L.Ty

  -- A derivation records which formation and term constructors were used.
  -- The family and its evidence are indices, so dependent application
  -- exposes the actual argument to the result type.
  mutual
    data Form : ∀ {Γ} (Ω : I.Context Γ) → ∀ {a} → I.Family Ω a → Type (ℓ-suc ℓ) where
      name : Form Ω (Name Ω)
      reply : ∀ {k} → Expr Ω (Name Ω) k → Form Ω (Reply Ω k)
      pi : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} →
        Form Ω A → Form (I.extend Ω A) B → Form Ω (I.Pi {Ω = Ω} A B)
      sigma : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} →
        Form Ω A → Form (I.extend Ω A) B → Form Ω (I.Sum {Ω = Ω} A B)
      weaken-form : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family Ω b} →
        Form Ω A → Form Ω B → Form (I.extend Ω B) (I.weaken {Ω = Ω} {A = B} A)
      at-form : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {x} →
        Form (I.extend Ω A) B → Expr Ω A x → Form Ω (I.at {Ω = Ω} {A = A} B x)

    data Expr : ∀ {Γ} (Ω : I.Context Γ) → ∀ {a} (A : I.Family Ω a) →
        I.Typed {Ω = Ω} A → Type (ℓ-suc ℓ) where
      top : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} → Form Ω A →
        Expr (I.extend Ω A) (I.weaken {Ω = Ω} {A = A} A) (I.newest {Ω = Ω} A)
      wk : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family Ω b} {x} → Form Ω B → Expr Ω A x →
        Expr (I.extend Ω B) (I.weaken {Ω = Ω} {A = B} A) (I.weaken-term {Ω = Ω} {A = B} A x)
      lam : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {y} →
        Form Ω A → Expr (I.extend Ω A) B y →
        Expr Ω (I.Pi {Ω = Ω} A B) (I.bind {Ω = Ω} {A = A} {B = B} y)
      app : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {f x} →
        Form (I.extend Ω A) B → Expr Ω (I.Pi {Ω = Ω} A B) f → Expr Ω A x →
        Expr Ω (I.at {Ω = Ω} {A = A} B x) (I.call {Ω = Ω} {A = A} {B = B} f x)
      pair : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {x y} →
        Form (I.extend Ω A) B → Expr Ω A x → Expr Ω (I.at {Ω = Ω} {A = A} B x) y →
        Expr Ω (I.Sum {Ω = Ω} A B) (I.pack {Ω = Ω} {A = A} {B = B} x y)
      first : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {p} →
        Form Ω A → Expr Ω (I.Sum {Ω = Ω} A B) p →
        Expr Ω A (I.first {Ω = Ω} {A = A} {B = B} p)
      second : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {B : I.Family (I.extend Ω A) b} {p} →
        Form Ω A → Form (I.extend Ω A) B → Expr Ω (I.Sum {Ω = Ω} A B) p →
        Expr Ω (I.at {Ω = Ω} {A = A} B (I.first {Ω = Ω} {A = A} {B = B} p))
          (I.second {Ω = Ω} {A = A} {B = B} p)

  interpret : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {x} → Expr Ω A x → I.Typed {Ω = Ω} A
  interpret {x = x} _ = x

  formation : ∀ {Γ} {Ω : I.Context Γ} {A : I.Family Ω a} {x} → Expr Ω A x → Form Ω A
  formation (top A) = weaken-form A A
  formation (wk B e) = weaken-form (formation e) B
  formation (lam A e) = pi A (formation e)
  formation (app B f x) = at-form B x
  formation (pair B x y) = sigma (formation x) B
  formation (first A p) = A
  formation (second A B p) = at-form B (first A p)

  module Signature {Γ} (Ω : I.Context Γ) where
    Under = I.extend Ω (Name Ω)
    AtKey = Reply Under (I.newest {Ω = Ω} (Name Ω))
    Dictionary = I.Pi {Ω = Ω} (Name Ω) AtKey
    Packet = I.Sum {Ω = Ω} (Name Ω) AtKey

    answer-form : Form Under AtKey
    answer-form = reply (top {Ω = Ω} name)

    dictionary : Form Ω Dictionary
    dictionary = pi name answer-form

    packet : Form Ω Packet
    packet = sigma name answer-form

  -- The caller supplies a reply dictionary and a packet at two distinct
  -- open variables. Choose the packet's key and ask the dictionary for
  -- a reply, which may differ from the reply originally stored there.
  module Open {Γ} (Ω : I.Context Γ) where
    private module Base = Signature Ω
    WithDictionary = I.extend Ω Base.Dictionary
    private module Mid = Signature WithDictionary
    Inputs = I.extend WithDictionary Mid.Packet
    private module Here = Signature Inputs

    source = I.newest {Ω = WithDictionary} Mid.Packet
    lookup = I.weaken-term {Ω = WithDictionary} {A = Mid.Packet}
      (I.weaken {Ω = Ω} {A = Base.Dictionary} Base.Dictionary) (I.newest {Ω = Ω} Base.Dictionary)

    source-expr : Expr Inputs Here.Packet source
    source-expr = top {Ω = WithDictionary} Mid.packet

    lookup-expr : Expr Inputs Here.Dictionary lookup
    lookup-expr = wk {Ω = WithDictionary} Mid.packet (top {Ω = Ω} Base.dictionary)

    key = I.first {Ω = Inputs} {A = Name Inputs} {B = Here.AtKey} source

    key-expr : Expr Inputs (Name Inputs) key
    key-expr = first {A = Name Inputs} {B = Here.AtKey} name source-expr

    answer-type : Form Inputs (Reply Inputs key)
    answer-type = reply key-expr

    chosen = I.call {Ω = Inputs} {A = Name Inputs} {B = Here.AtKey} lookup key
    chosen-expr : Expr Inputs (Reply Inputs key) chosen
    chosen-expr = app {A = Name Inputs} {B = Here.AtKey} Here.answer-form lookup-expr key-expr

    -- Abstract both open variables. The result family still reads the
    -- key from the bound packet, independently of its stored reply.
    ForPacket = I.Pi {Ω = WithDictionary} Mid.Packet (Reply Inputs key)
    Handler = I.Pi {Ω = Ω} Base.Dictionary ForPacket
    handler = I.bind {Ω = Ω} {A = Base.Dictionary} {B = ForPacket}
      (I.bind {Ω = WithDictionary} {A = Mid.Packet} {B = Reply Inputs key} chosen)

    handler-expr : Expr Ω Handler handler
    handler-expr = lam Base.dictionary (lam Mid.packet chosen-expr)

    handler-form : Form Ω Handler
    handler-form = formation handler-expr

    rebuilt = I.pack {Ω = Inputs} {A = Name Inputs} {B = Here.AtKey} key chosen
    rebuilt-expr : Expr Inputs Here.Packet rebuilt
    rebuilt-expr = pair {A = Name Inputs} {B = Here.AtKey} Here.answer-form key-expr chosen-expr

    unpacked = I.second {Ω = Inputs} {A = Name Inputs} {B = Here.AtKey} rebuilt
    unpacked-expr : Expr Inputs (Reply Inputs key) unpacked
    unpacked-expr = second {A = Name Inputs} {B = Here.AtKey} name Here.answer-form rebuilt-expr

    module Result = N.At Inputs (Reply Inputs key)

    -- Reading back the constructed pair contracts its projection. The
    -- dictionary application and the projection from the *open* packet survive.
    chosen-normal : fst (Result.normalize (interpret unpacked-expr)) ≡
      L.atomT (L.head (L.vs L.vz) L.· L.atomK (L.firstN (L.head L.vz)))
    chosen-normal = refl

    -- The observation pairs the output ticket with evidence at that key.
    -- Both components compute to those of the dictionary's chosen reply.
    pair-beta : Result.observe (interpret unpacked-expr) ≡ Result.observe (interpret chosen-expr)
    pair-beta = refl

    normalized-reply : Result.observe (Result.emit (Result.normalize (interpret unpacked-expr)))
                     ≡ Result.observe (interpret chosen-expr)
    normalized-reply = sym (Result.observes (interpret unpacked-expr)) ∙ pair-beta
