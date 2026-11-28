{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeBranchWords where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv; _∙ₑ_)
open import Cubical.Data.List using (List; []; _∷_; discreteList)
open import Cubical.Data.Nat using (ℕ; suc; discreteℕ)
open import Cubical.Data.Maybe using (Maybe; just; nothing; map-Maybe; just-inj; ¬nothing≡just)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-assoc-≃; Σ-contractFst)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete→isSet)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeNormalWords as NF
import GenerativeObservationArchive as A
import GenerativeObservationSequence as Q
import GenerativeSequenceEncoding as E
import GenerativeBranchArchive as B
import GenerativeBranchSource as Src
import GenerativeWireScope as Scope

Words = List ℕ

module Protocol {Addr : Type} (methods : E.Names Addr) where
  private
    module N = B.Normal Addr
    open E.Names methods

    -- 2 starts a demand. 3 ends a branch and 1 continues it at the
    -- selected result. 4 inspects a method, whose name is a singleton
    -- word field. 5, 6, and 7+n retain the sequence operand encoding.
    pattern datum n = suc (suc (suc (suc (suc (suc (suc n))))))

    words : Words → Words → Words
    words [] rest = 6 ∷ rest
    words (n ∷ xs) rest = datum n ∷ words xs rest

    input : ∀ {Γ} → A.Input Γ → Words → Words
    input (A.pair k u) rest = 5 ∷ words (NF.normal k) (words (NF.normal u) rest)

    mutual
      writeB : ∀ {Γ} → N.Block Γ → Words → Words
      writeB (N.demand p r) rest = 2 ∷ input p (writeW r rest)

      writeW : ∀ {Γ p} → N.Ways Γ p → Words → Words
      writeW (N.finish d) rest = 3 ∷ input d rest
      writeW (N.follow d b) rest = 1 ∷ input d (writeB b rest)
      writeW (N.inspect a d l r) rest =
        4 ∷ words (label a ∷ []) (input d (writeW l (writeW r rest)))

    -- Scope-dependent parser actions live only in the local receiver.
    -- Parsing a demand first recovers its head, then passes that exact
    -- input into the pending ways. Each follow parses its next source
    -- at the scope enlarged by both result slots.
    Input = (Γ : L.Ctx) → Maybe (A.Input Γ)
    Body = (Γ : L.Ctx) → Maybe (N.Block Γ)
    Ways = (Γ : L.Ctx) (h : A.Input Γ) → Maybe (N.Ways Γ h)

    zip : ∀ {P Q R : Type} → (P → Q → R) → Maybe P → Maybe Q → Maybe R
    zip f (just p) (just q) = just (f p q)
    zip _ _ _ = nothing

    zip4 : ∀ {P Q R S T : Type} → (P → Q → R → S → T) → Maybe P → Maybe Q → Maybe R → Maybe S → Maybe T
    zip4 f (just p) (just q) (just r) (just s) = just (f p q r s)
    zip4 _ _ _ _ _ = nothing

    get : Words → Words → Input
    get k u Γ = zip A.pair (NF.parse Γ L.key k) (NF.parse Γ L.ticket u)

    enter : ∀ {Γ} → Maybe (A.Input Γ) → Ways → Maybe (N.Block Γ)
    enter (just p) r = map-Maybe (N.demand p) (r _ p)
    enter nothing _ = nothing

    begin : Input → Ways → Body
    begin h r Γ = enter (h Γ) r

    done : Input → Ways
    done d Γ h = map-Maybe N.finish (d (Γ L.▻ L.ticket))

    continue : Input → Body → Ways
    continue d b Γ h = zip N.follow (d (Γ L.▻ L.ticket)) (b (Q.result-arity Γ))

    readAt : ℕ → Input → Ways → Ways → Ways
    readAt i d l r Γ h = zip4 N.inspect (lookup i) (d (Γ L.▻ L.ticket)) (l Γ h) (r Γ h)

    data Piece : Type where
      fieldWords : Words → Piece
      operand : Input → Piece
      ways : Ways → Piece
      block : Body → Piece

    Stack = List Piece

    apply : ℕ → Stack → Maybe Stack
    apply 2 (operand h ∷ ways r ∷ s) = just (block (begin h r) ∷ s)
    apply 3 (operand d ∷ s) = just (ways (done d) ∷ s)
    apply 1 (operand d ∷ block b ∷ s) = just (ways (continue d b) ∷ s)
    apply 4 (fieldWords (a ∷ []) ∷ operand d ∷ ways l ∷ ways r ∷ s) =
      just (ways (readAt a d l r) ∷ s)
    apply 5 (fieldWords k ∷ fieldWords u ∷ s) = just (operand (get k u) ∷ s)
    apply 6 s = just (fieldWords [] ∷ s)
    apply (datum n) (fieldWords xs ∷ s) = just (fieldWords (n ∷ xs) ∷ s)
    apply _ _ = nothing

    step : ℕ → Maybe Stack → Maybe Stack
    step _ nothing = nothing
    step n (just s) = apply n s

    scan : Words → Maybe Stack
    scan [] = just []
    scan (n ∷ ns) = step n (scan ns)

    at-scope : (Γ : L.Ctx) → Maybe Stack → Maybe (N.Block Γ)
    at-scope Γ (just (block b ∷ [])) = b Γ
    at-scope _ _ = nothing

    putInput : ∀ {Γ} → A.Input Γ → Input
    putInput (A.pair k u) = get (NF.normal k) (NF.normal u)

    mutual
      putBlock : ∀ {Γ} → N.Block Γ → Body
      putBlock (N.demand h r) = begin (putInput h) (putWays r)

      putWays : ∀ {Γ h} → N.Ways Γ h → Ways
      putWays (N.finish d) = done (putInput d)
      putWays (N.follow d b) = continue (putInput d) (putBlock b)
      putWays (N.inspect a d l r) = readAt (label a) (putInput d) (putWays l) (putWays r)

    Pushes : (Words → Words) → Piece → Type
    Pushes put x = ∀ {ws s} → scan ws ≡ just s → scan (put ws) ≡ just (x ∷ s)

    field-ok : (xs : Words) → Pushes (words xs) (fieldWords xs)
    field-ok [] h = cong (step 6) h
    field-ok (x ∷ xs) h = cong (step (datum x)) (field-ok xs h)

    input-ok : ∀ {Γ} (p : A.Input Γ) → Pushes (input p) (operand (putInput p))
    input-ok (A.pair k u) h = cong (step 5) (field-ok (NF.normal k) (field-ok (NF.normal u) h))

    mutual
      block-ok : ∀ {Γ} (b : N.Block Γ) → Pushes (writeB b) (block (putBlock b))
      block-ok (N.demand p r) {ws} h = cong (step 2)
        (input-ok p {ws = writeW r ws} (ways-ok r {ws = ws} h))

      ways-ok : ∀ {Γ p} (r : N.Ways Γ p) → Pushes (writeW r) (ways (putWays r))
      ways-ok (N.finish d) {ws} h = cong (step 3) (input-ok d {ws = ws} h)
      ways-ok (N.follow d b) {ws} h = cong (step 1)
        (input-ok d {ws = writeB b ws} (block-ok b {ws = ws} h))
      ways-ok (N.inspect a d l r) {ws} h = cong (step 4)
        (field-ok (label a ∷ []) {ws = input d (writeW l (writeW r ws))}
          (input-ok d {ws = writeW l (writeW r ws)}
            (ways-ok l {ws = writeW r ws} (ways-ok r {ws = ws} h))))

    read-input : ∀ {Γ} (p : A.Input Γ) → putInput p Γ ≡ just p
    read-input (A.pair k u) i = zip A.pair (NF.round k i) (NF.round u i)

    mutual
      read-block : ∀ {Γ} (b : N.Block Γ) → putBlock b Γ ≡ just b
      read-block (N.demand p r) = cong (λ h → enter h (putWays r)) (read-input p) ∙
        cong (map-Maybe (N.demand p)) (read-ways r)

      read-ways : ∀ {Γ p} (r : N.Ways Γ p) → putWays r Γ p ≡ just r
      read-ways (N.finish d) = cong (map-Maybe N.finish) (read-input d)
      read-ways (N.follow d b) = cong₂ (zip N.follow) (read-input d) (read-block b)
      read-ways (N.inspect a d l r) i =
        zip4 N.inspect (known a i) (read-input d i) (read-ways l i) (read-ways r i)

  send : ∀ {Γ} → B.Block Addr Γ → Words
  send b = writeB b []

  parse : (Γ : L.Ctx) → Words → Maybe (B.Block Addr Γ)
  parse Γ ws = at-scope Γ (scan ws)

  round : ∀ {Γ} (b : B.Block Addr Γ) → parse Γ (send b) ≡ just b
  round {Γ} b = cong (at-scope Γ) (block-ok b {ws = []} {s = []} refl) ∙ read-block b

  Decoded : L.Ctx → Words → Type
  Decoded Γ ws = Σ[ b ∈ B.Block Addr Γ ] send b ≡ ws

  unique : ∀ {Γ} {b c : B.Block Addr Γ} → send b ≡ send c → b ≡ c
  unique {Γ} {b} {c} p = just-inj b c (sym (round b) ∙ cong (parse Γ) p ∙ round c)

  decode : (Γ : L.Ctx) (ws : Words) → Dec (Decoded Γ ws)
  decode Γ ws = decide (parse Γ ws) refl
    where
    recovered : (x : Decoded Γ ws) → parse Γ ws ≡ just (fst x)
    recovered (b , q) = sym (cong (parse Γ) q) ∙ round b

    decide : (v : Maybe (B.Block Addr Γ)) → parse Γ ws ≡ v → Dec (Decoded Γ ws)
    decide nothing p = no (λ x → ¬nothing≡just (sym p ∙ recovered x))
    decide (just b) p with discreteList discreteℕ (send b) ws
    ... | yes same = yes (b , same)
    ... | no bad = no (λ x → bad (cong send (just-inj b (fst x) (sym p ∙ recovered x)) ∙ snd x))

  Accepted : ∀ {Γ} → G.Tel Γ → Words → Type
  Accepted {Γ} s ws = Σ[ b ∈ B.Block Addr Γ ] (send b ≡ ws) × B.Receipt s b

  accept : ∀ {Γ} {s : G.Tel Γ} → G.Valid s → (ws : Words) → Dec (Accepted s ws)
  accept {Γ} {s} V ws = Scope.checkUnique {emit = send {Γ}} ws (decode Γ ws)
    (λ b c → unique {b = b} {c = c}) (B.Receipt s) (B.receive V)

  -- The bytes determine the program. All remaining choices at admission
  -- are exactly the choices of a typing receipt for that program, down
  -- to its independently underwritten and dormant successor blocks.
  receipts : ∀ {Γ} (s : G.Tel Γ) (b : B.Block Addr Γ) →
    Accepted s (send b) ≃ B.Receipt s b
  receipts {Γ} s b = invEquiv (Σ-assoc-≃ {C = λ w _ → B.Receipt s w}) ∙ₑ
    Σ-contractFst {B = λ d → B.Receipt s (fst d)} ((b , refl) , single)
    where
    single : (d : Decoded Γ (send b)) → (b , refl) ≡ d
    single (w , p) =
      Σ≡Prop (λ x → Discrete→isSet (discreteList discreteℕ) (send x) (send b)) (unique (sym p))

  from-source : ∀ {Γ} {s : G.Tel Γ} (V : G.Valid s) (b : Src.Block Addr s) →
    Accepted s (send (B.archive b))
  from-source V b = B.archive b , refl , B.complete V b
