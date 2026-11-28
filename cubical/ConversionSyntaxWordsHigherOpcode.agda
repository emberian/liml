{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxWordsHigherOpcode where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing; map-Maybe)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inr)
open import Cubical.Data.Unit.Base using (tt*)
import ConversionSyntaxWords as W
import ConversionSyntaxWordsHigher as Link
import ConversionSyntaxWordsHigherAddress as Ref
import ConversionSyntaxWordsHigherTerms as Terms
import ConversionSyntaxWordsOpcode as Opcode

module For (LexTerm TypeCode : Type₀) where
  module Host = Opcode.Host LexTerm TypeCode
    using (Frame; Request; Overlay; Action; Error; frame; issue; capture; arguments;
           install; read; module Request; module Frame; module Driver; module V)
  module T = Terms.For Host.Action
  module H = Link.For Host.Frame Host.Action Host.Error Host.read

  -- Partially applying this resident closes over an address. Its caller
  -- later supplies the callback to run at that address. The guard between
  -- capture and callback inspects the freshly returned frame.
  private
    body : T.Expr ((T.ε T.▻ T.Address) T.▻ (T.Address T.⇒ T.Script)) T.Script
    body = T.seqT (T.actT (T.addrT (Ref.relative W.now)) (Host.capture 1))
      (T.ifT (T.addrT (Ref.relative W.now)) 0 5
        (T.appT (T.varT T.vz) (T.varT (T.vs T.vz))) (T.codeT Link.halt))

  after-capture : T.Expr T.ε (T.Address T.⇒ (T.Address T.⇒ T.Script) T.⇒ T.Script)
  after-capture = T.lamT (T.lamT body)

  saved-callback : T.Expr T.ε ((T.Address T.⇒ T.Script) T.⇒ T.Script)
  saved-callback = T.appT after-capture (T.addrT (Ref.capture 0))

  issuer : Host.Overlay → T.Expr T.ε (T.Address T.⇒ T.Script)
  issuer g = T.lamT (T.actT (T.varT T.vz) (Host.issue g))

  resident : Host.Overlay → T.Expr T.ε T.Script
  resident g = T.appT saved-callback (issuer g)

  emitted : Host.Overlay → Link.Code Host.Action
  emitted g = Link.invoke (Ref.relative W.now) (Host.capture 1)
      (Link.test (Ref.relative W.now) 0 5
        (Link.invoke (Ref.capture 0) (Host.issue g) Link.halt) Link.halt)

  captured-slot : T.Runs T.nil saved-callback (T.closure body (T.push T.nil (T.refV (Ref.capture 0))))
  captured-slot = T.appR (T.lamR (T.lamT body)) (T.addrR (Ref.capture 0)) (T.enter (T.lamR body))

  emits : (g : Host.Overlay) → T.Runs T.nil (resident g) (T.treeV (emitted g))
  emits g = T.appR captured-slot (T.lamR (T.actT (T.varT T.vz) (Host.issue g))) (T.enter
    (T.seqR (T.actR (Host.capture 1) (T.addrR (Ref.relative W.now)))
      (T.ifR 0 5 (T.addrR (Ref.relative W.now))
        (T.appR (T.varR T.vz) (T.varR (T.vs T.vz)) (T.enter (T.actR (Host.issue g) (T.varR T.vz))))
        (T.codeR Link.halt))))

  normalized-code : Host.Overlay → Link.Code Host.Action
  normalized-code g = T.Model.eval (T.L.embed (T.N.nf (T.elaborate (resident g)))) tt*

  normalized-emits : (g : Host.Overlay) → normalized-code g ≡ emitted g
  normalized-emits g = T.normal-run (emits g)

  -- Advance the first primitive by the actual vat reply and inspect the
  -- arguments of the next primitive. A finished program has no such call.
  next-call : ∀ {s} → Host.V.Program s → Host.Frame →
              Maybe (W.Phase × Host.Frame × Host.Frame × Host.Action)
  next-call (Host.V.P.ret _) _ = nothing
  next-call (Host.V.P.call _ k) f = Host.arguments (k (inr f))

  module Installed (live-request saved-request : Host.Request)
                   (initial-facts historical : Opcode.Facts) (g : Host.Overlay) where
    live = Host.frame live-request Opcode.opened initial-facts
    saved = Host.frame saved-request (Opcode.captured 1 (0 ∷ [])) historical
    pool = saved ∷ []

    linked : (hs : List Host.Frame) → Host.V.Program (H.raw live hs pool [] 2)
    linked hs = H.W.exec (Link.link (suc (length hs)) 1 (T.evaluate (resident g) tt*))
                         (H.raw live hs pool [] 2)

    linked-normal : (hs : List Host.Frame) →
      H.W.exec (Link.link (suc (length hs)) 1 (normalized-code g)) (H.raw live hs pool [] 2) ≡ linked hs
    linked-normal hs = cong (λ t → H.W.exec (Link.link (suc (length hs)) 1 t) (H.raw live hs pool [] 2))
                             (normalized-emits g)

    -- Capture is issued at the receiving cut even when older live frames
    -- sit in front of the lexical pool.
    first-call : (hs : List Host.Frame) →
      Host.arguments (linked hs) ≡ just (W.now , live , live , Host.capture 1)
    first-call hs = refl

    module Received (q : Host.Request) (rechecked : Opcode.Facts) where
      successful = Host.frame q (Opcode.captured 1 (0 ∷ [])) rechecked
      denied = Host.frame q (Opcode.terminal (6 ∷ [])) rechecked

      -- One new frame now lies in front of the original live prefix. The
      -- later callback selects slot zero of the same lexical pool.
      later-issue : (hs : List Host.Frame) →
        next-call (linked hs) successful ≡
        just (Ref.address (suc (suc (length hs))) 1 (Ref.capture 0) ,
              successful , saved , Host.issue g)
      later-issue hs = cong (λ p → next-call p successful)
        (H.compile-exact (T.evaluate (resident g) tt*) live hs pool [] 2)

      denial-skips-issue : (hs : List Host.Frame) → next-call (linked hs) denied ≡ nothing
      denial-skips-issue hs = refl

      module Driver (raw : (action count : ℕ) → Opcode.Words → Opcode.Facts →
                           Host.Request → ℕ → Opcode.Words) where
        module D = Host.Driver raw

        -- The selected request, tape and provisional reply all belong to the
        -- saved capture. The table passed to the host is supplied by the
        -- frame returned to the current vat.
        receiving-facts : D.act successful saved (Host.issue g) ≡
          inr (D.apply 2 1 (0 ∷ []) rechecked (Host.install g saved-request)
                       (Host.Request.provisional saved-request))
        receiving-facts = refl

        dispatch : W.Phase × Host.Frame × Host.Frame × Host.Action → Host.Error ⊎ Host.Frame
        dispatch (_ , current , origin , op) = D.act current origin op

        linked-issue : (hs : List Host.Frame) →
          map-Maybe dispatch (next-call (linked hs) successful) ≡
          just (inr (D.apply 2 1 (0 ∷ []) rechecked (Host.install g saved-request)
                             (Host.Request.provisional saved-request)))
        linked-issue hs = cong (map-Maybe dispatch) (later-issue hs)
