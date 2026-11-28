{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameFlight where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite; subst⁻Subst)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.Data.Bool using (Bool; false; true; not; notnot)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt; tt*)
import ConversionFrameRequest
import TwoPort as Port
import TicketCompilation as Ticket
import OpenImageSyntax as Wire

-- The native clock stores every letter. Its two-port action, which is
-- separately observable, factors through the parity of the swap letters.
Word = List Bool

code : Word → ℕ
code w = Wire.clock (map (λ b → 0 , 0 , b) w)

odd : Word → Bool
odd [] = false
odd (false ∷ w) = odd w
odd (true ∷ w) = not (odd w)

flip : Bool → Bool → Bool
flip false b = b
flip true b = not b

port : Bool → Word → Bool
port b w = flip b (odd w)

physical : Word → Port.standard ≡ Port.standard
physical [] = refl
physical (false ∷ w) = physical w
physical (true ∷ w) = Port.swap ∙ physical w

action : (w : Word) (b : Bool) → subst Port.Address (physical w) b ≡ port b w
action [] false = substRefl {B = Port.Address} {x = Port.standard} false
action [] true = substRefl {B = Port.Address} {x = Port.standard} true
action (false ∷ w) false = action w false
action (false ∷ w) true = action w true
action (true ∷ w) b = substComposite Port.Address Port.swap (physical w) b
  ∙ cong (subst Port.Address (physical w)) (Port.rename b) ∙ action w (not b) ∙ toggle b
  where
  toggle : (v : Bool) → port (not v) w ≡ port v (true ∷ w)
  toggle false = refl
  toggle true = sym (notnot (odd w))

invol : (w : Word) (b : Bool) → port (port b w) w ≡ b
invol w b with odd w | b
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl

incoming : (w : Word) (b : Bool) → subst Port.Address (sym (physical w)) b ≡ port b w
incoming w b =
  cong (subst Port.Address (sym (physical w))) (sym (action w (port b w) ∙ invol w b))
  ∙ subst⁻Subst Port.Address (physical w) (port b w)

module Source = ConversionFrameRequest.Requests Port.TwoPort Ticket.Ticket (λ _ q → q)
module Local = Ticket.Resident
module H = Local.Handoff
module M = Source.M

Fact = ℕ × ℕ × ℕ

-- The first-order branch has already passed affine-key and source typing
-- checks. k is the evaluated key; eval is the selected resident body's
-- denotation on an environment in the order of requestTransport.rq_context.
module Flight (k : ℕ) (start : Bool) (pre post branch : Word) (vs : List ℕ)
              (n : ℕ) (b : Bool) (eval : List ℕ → ℕ) where
  suffix = post ++ branch
  route = physical suffix
  whole = pre ++ suffix
  src = Wire.bit (port start pre)
  dst = Wire.bit (port start whole)
  stamp = code whole

  w : Ticket.Ticket Port.standard
  w = lift (n , b)

  env = M.sourceEnv (Port.standard , Port.standard , route , w)
  module S = Source.Source {Γ = M.envCon} {x = H.from} {A = Ticket.Ticket} env (λ _ _ → Unit)
  module K = S.Key Local.local H.destination H.routeProof

  -- This is the outgoing boundary of the same source frame used for
  -- receiving. No value for the destination's reply appears in its type.
  transfer = K.leg tt
  arrival = S.save K.K.changed (K.carry tt)

  sourceW = Ticket.encode w
  pushedW = Ticket.encode (S.C.warrant arrival)
  forward-law : pushedW ≡ Ticket.pack n (port b suffix)
  forward-law = cong Ticket.encode (Ticket.carry route n b) ∙ cong (Ticket.pack n) (action suffix b)

  offer = k ∷ src ∷ dst ∷ stamp ∷ sourceW ∷ pushedW ∷ []
  numeric-offer = k ∷ src ∷ dst ∷ stamp ∷ Ticket.pack n b ∷ Ticket.pack n (port b suffix) ∷ []

  offer-agreement : offer ≡ numeric-offer
  offer-agreement i = k ∷ src ∷ dst ∷ stamp ∷ sourceW ∷ forward-law i ∷ []

  warrant-facts : Fact × Fact
  warrant-facts = (src , k , sourceW) , (dst , k , pushedW)

  module Return (m : ℕ) (r : Bool) where
    actual : Ticket.Ticket Port.standard
    actual = lift (m , r)
    module AtReply = S.C.ReplyAt transfer actual

    -- Reading the actual reindexed clause reaches its original reply.
    -- Ticket.replay uses the source evaluator for the archived command.
    clause-value = Local.replay Port.standard Port.standard route w actual

    waiting-branch : clause-value ≡ AtReply.received
    waiting-branch = refl

    run-branch : M.P.value (S.C.callback arrival actual) tt* ≡ AtReply.received
    run-branch = refl

    pulled = Ticket.encode clause-value
    fresh = Ticket.encode actual
    backward-law : pulled ≡ Ticket.pack m (port r suffix)
    backward-law = cong Ticket.encode (waiting-branch ∙ Ticket.carry (sym route) m r)
                   ∙ cong (Ticket.pack m) (incoming suffix r)

    reply-facts : Fact × Fact
    reply-facts = (2 + src , k , pulled) , (2 + dst , k , fresh)

    -- The public result is 1 followed by the offered fields, the old and
    -- new replies, and the result of running the body on that environment.
    receipt = 1 ∷ (offer ++ (pulled ∷ fresh ∷ eval (pulled ∷ sourceW ∷ stamp ∷ src ∷ vs) ∷ []))
    numeric-receipt = 1 ∷ (numeric-offer ++
      (Ticket.pack m (port r suffix) ∷ Ticket.pack m r ∷
       eval (Ticket.pack m (port r suffix) ∷ Ticket.pack n b ∷ stamp ∷ src ∷ vs) ∷ []))

    receipt-agreement : receipt ≡ numeric-receipt
    receipt-agreement i = 1 ∷ (offer-agreement i ++
      (backward-law i ∷ fresh ∷ eval (backward-law i ∷ sourceW ∷ stamp ∷ src ∷ vs) ∷ []))
