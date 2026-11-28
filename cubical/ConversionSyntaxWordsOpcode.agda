{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsOpcode where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (tt*)
open import Agda.Builtin.Nat using (_==_)
import ConversionSyntaxWords as W
import ConversionSyntaxWordsExecution as Execution

Words = List ℕ
Facts = List (ℕ × ℕ × ℕ)

drop : ℕ → Words → Words
drop zero xs = xs
drop (suc _) [] = []
drop (suc n) (_ ∷ xs) = drop n xs

-- The decoded frame view in conversionSourceFrame. The stored prefix remains
-- available when returning, while source guards inspect the offer after it.
data View : Type₀ where
  opened : View
  captured issued : (count : ℕ) → Words → View
  terminal : Words → View

visible : View → Words
visible opened = []
visible (captured n tape) = 5 ∷ tape
visible (issued n tape) = 7 ∷ drop n tape
visible (terminal out) = out

-- Term and TypeCode are lexical data in the archived request. The decoded
-- driver calls the host's df_run with this payload and the receiving facts.
module Host (Term TypeCode : Type₀) where
  Row = ℕ × List Bool × Term
  record Request : Type₀ where
    field
      mode selected : ℕ
      old : List Row
      fresh : Words
      donors : List Row
      seams : List (ℕ × ℕ)
      env : Words
      start : Bool
      pre post : List Bool
      lhs rhs : Term
      warrant provisional : ℕ
      returns : TypeCode

  data Overlay : Type₀ where
    keep : Overlay
    grow : ℕ → ℕ → Words → List Row → List (ℕ × ℕ) → Overlay

  install : Overlay → Request → Request
  install keep q = q
  install (grow m i fs ds ss) q = record q
    { mode = m ; selected = i ; fresh = Request.fresh q ++ fs
    ; donors = Request.donors q ++ ds ; seams = Request.seams q ++ ss }

  record Frame : Type₀ where
    constructor frame
    field
      request : Request
      view : View
      facts : Facts

  data Action : Type₀ where
    capture : ℕ → Action
    reload issue : Overlay → Action
    respond : ℕ → Action

  data Error : Type₀ where wrong-phase : Error

  module Driver (raw : (action count : ℕ) → Words → Facts → Request → (answer : ℕ) → Words) where
    decode : (action count : ℕ) → Words → Facts → Request → Words → Frame
    decode a n tape facts q [] = frame q (terminal []) facts
    decode a n tape facts q (h ∷ rest) with (a == 0) and (h == 5) | (a == 2) and (h == 7)
    ... | true | _ = frame q (captured n rest) facts
    ... | false | true = frame (record q { provisional = 0 }) (issued n (tape ++ rest)) facts
    ... | false | false = frame q (terminal (h ∷ rest)) facts

    apply : (action count : ℕ) → Words → Facts → Request → (answer : ℕ) → Frame
    apply a n tape fs q v = decode a n tape fs q (raw a n tape fs q v)

    drive : Facts → Request → View → Action → Error ⊎ Frame
    drive fs q opened (capture n) = inr (apply 0 n [] fs q (Request.provisional q))
    drive fs q (captured n tape) (reload g) = inr (apply 1 n tape fs (install g q) (Request.provisional q))
    drive fs q (captured n tape) (issue g) = inr (apply 2 n tape fs (install g q) (Request.provisional q))
    drive fs q (issued n tape) (respond v) with (Request.provisional q == 0) and (length tape == n + 6)
    ... | true = inr (apply 3 n tape fs q v)
    ... | false = inl wrong-phase
    drive _ _ _ _ = inl wrong-phase

    act : Frame → Frame → Action → Error ⊎ Frame
    act live origin = drive (Frame.facts live) (Frame.request origin) (Frame.view origin)

    current-facts : (live origin : Frame) (stale : Facts) (op : Action) →
      act live (record origin { facts = stale }) op ≡ act live origin op
    current-facts live origin stale op = refl

  private
    field-at : Words → ℕ → Maybe ℕ
    field-at [] _ = nothing
    field-at (v ∷ _) zero = just v
    field-at (_ ∷ vs) (suc i) = field-at vs i

  read : Frame → ℕ → Maybe ℕ
  read f = field-at (visible (Frame.view f))

  module V = W.For Frame Action Error read
    using (State; state; pathLog; fuel; entry; Program; module P; module L;
           source; exec; compile-exact; ok; paused; refused; attempt)

  -- Issue using the saved request, then inspect the tag and clock of
  -- the frame just returned. These are the sdf_clock_program field numbers.
  clock-program : Overlay → W.Prog Action
  clock-program g = W.thenP (W.perform (W.past 0) (issue g))
    (W.ifP W.now 0 7 (W.ifP W.now 4 3 (W.perform W.now (respond 21))
                                     (W.perform W.now (respond 30))) W.skip)

  arguments : ∀ {s} → V.Program s → Maybe (W.Phase × Frame × Frame × Action)
  arguments (V.P.ret _) = nothing
  arguments (V.P.call (V.attempt {current = c} ph op o _) _) = just (ph , c , o , op)

  module Exchange (q : Request) (live-facts archived-facts : Facts) (g : Overlay) where
    live = frame q opened live-facts
    saved = frame q (captured 1 (0 ∷ [])) archived-facts
    start : ℕ → V.State
    start n = V.state (live ∷ saved ∷ []) [] n

    program : (n : ℕ) → V.Program (start n)
    program n = V.exec (W.compile (clock-program g)) (start n)

    same-source : (n : ℕ) → program n ≡ V.L.normal (V.source (clock-program g) (start n))
    same-source n = V.compile-exact (clock-program g) (start n)

    first-issue : arguments (program 2) ≡ just (W.past 0 , live , saved , issue g)
    first-issue = refl

    -- The six offer words after the archived prefix are key, original port,
    -- destination port, clock, original warrant, and transported warrant.
    offer : Bool → Words
    offer true = 7 ∷ 0 ∷ 1 ∷ 3 ∷ 12 ∷ 13 ∷ []
    offer false = 7 ∷ 0 ∷ 0 ∷ 2 ∷ 12 ∷ 12 ∷ []

    offered : Bool → Frame
    offered b = frame (record (install g q) { provisional = 0 }) (issued 1 (0 ∷ offer b)) live-facts

    chosen-reply : Bool → ℕ
    chosen-reply true = 21
    chosen-reply false = 30

    -- For either reply from the issuing vat, the very next primitive uses
    -- the offered frame as both the current and selected frame.
    after-offer : Bool → Maybe (W.Phase × Frame × Frame × Action)
    after-offer b = continue (program 2)
      where
      continue : ∀ {s} → V.Program s → Maybe (W.Phase × Frame × Frame × Action)
      continue (V.P.ret _) = nothing
      continue (V.P.call _ k) = arguments (k (inr (offered b)))

    return-arguments : (b : Bool) → after-offer b ≡
      just (W.now , offered b , offered b , respond (chosen-reply b))
    return-arguments true = refl
    return-arguments false = refl

    completed : (b : Bool) (last : Frame) → V.P.Play (program 2)
    completed true last = inr (offered true) , inr last , tt*
    completed false last = inr (offered false) , inr last , tt*

    completed-tape : (b : Bool) (last : Frame) →
      V.pathLog (V.P.end (program 2) (completed b last)) ≡
        V.entry W.now (respond (chosen-reply b)) (offered b) last ∷
        V.entry (W.past 0) (issue g) saved (offered b) ∷ []
    completed-tape true _ = refl
    completed-tape false _ = refl

    -- A worker denial is a terminal response; the guard skips the return.
    -- A wrong-phase refusal instead ends at the original history.
    denied = frame q (terminal (6 ∷ 1 ∷ 1 ∷ 7 ∷ 13 ∷ [])) live-facts
    denied-play : V.P.Play (program 2)
    denied-play = inr denied , tt*
    denied-end : V.P.end (program 2) denied-play ≡
      V.state (denied ∷ live ∷ saved ∷ []) (V.entry (W.past 0) (issue g) saved denied ∷ []) 1
    denied-end = refl
    denied-status : V.P.value (program 2) denied-play ≡ V.ok
    denied-status = refl
    refused-play : V.P.Play (program 2)
    refused-play = inl wrong-phase , tt*
    refused-end : V.P.end (program 2) refused-play ≡ start 1
    refused-end = refl
    refused-status : V.P.value (program 2) refused-play ≡ V.refused (W.past 0) (issue g) wrong-phase
    refused-status = refl

    paused-status : V.P.value (program 0) tt* ≡ V.paused (W.past 0) (issue g)
    paused-status = refl

    module Installed (raw : (action count : ℕ) → Words → Facts → Request → ℕ → Words) where
      module D = Driver raw
      module E = Execution.For Frame Action Error read D.act using (observe; eval; source-exact)

      -- The actual host reply determines which of the two plays is available.
      -- These equations retain the lexical request and issue at today's facts.
      receives-offer : (b : Bool) →
        raw 2 1 (0 ∷ []) live-facts (install g q) (Request.provisional q) ≡ 7 ∷ offer b →
        D.act live saved (issue g) ≡ inr (offered b)
      receives-offer b sent = cong (λ ws → inr (D.decode 2 1 (0 ∷ []) live-facts (install g q) ws)) sent

      dispatch-return : (b : Bool) →
        D.act (offered b) (offered b) (respond (chosen-reply b)) ≡
        inr (D.apply 3 1 (0 ∷ offer b) live-facts (Frame.request (offered b)) (chosen-reply b))
      dispatch-return true = refl
      dispatch-return false = refl

      drive-compiled : (n : ℕ) → E.observe (program n) ≡ E.eval (clock-program g) (start n)
      drive-compiled n = cong E.observe (same-source n) ∙ E.source-exact (clock-program g) (start n)
