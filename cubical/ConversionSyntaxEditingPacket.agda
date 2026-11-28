{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionSyntaxEditingPacket where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Equiv using (_≃_; _∙ₑ_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv)
open import ConversionSyntaxEditing using (Script; stop; inspect)
import ConversionSyntaxEditing
import RequestConversion

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  module E = ConversionSyntaxEditing.At X F gate
  module RC = RequestConversion.At X F gate
  module M = E.M
  module L = RC.L
  module R = L.Request
  open M using (Con; Tm; Body; Sub; Conv; inst; cons; after; extend; evidence;
                denote; specialiseBody; specialise-sound)
  open M.P using (Program; Play)

  module _ {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ} where
    -- Keep the source derivation of the clock with the parked request. Two
    -- clock programs can have the same end keys and different actions.
    record Target (d : L.Request {Γ = Γ} {x = x} {A = A}) : Type (ℓ-suc ℓ) where
      constructor recorded
      field
        {name} : G → X
        key : Tm G (λ _ → X) name
        {clock} : (g : G) → R.nameOf d g ≡ name g
        proof : Tm G (λ g → R.nameOf d g ≡ name g) clock

    authored : (d : L.Request {Γ = Γ} {x = x} {A = A}) {z : G → X}
      (key : Tm G (λ _ → X) z) → RC.W.Derivation (R.key d) key → Target d
    authored d key derivation = recorded key (RC.W.program derivation)

    install : ∀ {B} (d : L.Request {Γ = Γ} {x = x} {A = A}) →
      Body (extend Γ (evidence (R.key d))) (R.destination d) B →
      L.Request {Γ = Γ} {x = x} {A = B}
    install d b = L.request (R.key d) (R.permit d) (R.route d) b

    module Parked (d : L.Request {Γ = Γ} {x = x} {A = A}) (entry : Target d) where
      module T = Target entry
      module K = RC.Key d T.key T.proof
      after-change = K.changed

      -- Any body typed under the converted reply binder can be reclosed.
      -- The original request need not admit a term for the supplied edit.
      module Editor {B : X → Type ℓ} where
        NewBody = Body K.New (R.destination after-change) B
        header : E.Doc Γ x B (inspect stop stop stop)
        header = E.ask T.key K.new-permit (R.route after-change) E.hole

        replace : NewBody → Body Γ x B
        replace = E.reclose header

        read-after-write : (b : NewBody) →
          E.cut (inspect stop stop stop) (replace b) ≡ (header , b)
        read-after-write b = refl

        -- Converting a source edit and editing with its substituted body
        -- give literally the same checked demand, including its warrant.
        module Before (b : Body (extend Γ (evidence (R.key d))) (R.destination d) B) where
          module First = RC.Key (install d b) T.key T.proof
          edit-commutes : L.asking First.changed ≡
            replace (specialiseBody {Δ = K.New} b K.reply-sub)
          edit-commutes = refl

      write-unchanged : Editor.replace (R.clause after-change) ≡ L.asking after-change
      write-unchanged = refl

      module Supply {D : Type ℓ} (Δ : Con D) {s : D → G} (σ : Sub D G s)
                    {v : (h : D) → F (T.name (s h))}
                    (ticket : Tm D (λ h → F (T.name (s h))) v) where
        supplied : Sub D (Σ G (λ g → F (T.name g))) (λ h → s h , v h)
        supplied = cons σ ticket

        recovered : Sub D (Σ G (λ g → F (R.nameOf d g)))
                           (λ h → s h , K.back (s h) (v h))
        recovered = after K.reply-sub supplied

        -- Both the authority and the path term remain available to a
        -- source inspector after the original environment is specialised.
        key = inst T.key σ
        clock-proof = inst T.proof σ
        warrant = inst K.new-permit σ

        route = inst (R.route after-change) supplied
        route-conversion : Conv D route (inst (R.route d) recovered)
        route-conversion = M.instComp (R.route d) K.reply-sub supplied

        reopen : ∀ {B} → Editor.NewBody {B = B} → Body Δ (λ h → R.destination after-change (s h , v h)) B
        reopen b = specialiseBody {Δ = Δ} b supplied

        resumed = reopen (R.clause after-change)

        -- A retained old receipt can have any authored path into the new
        -- ticket. Its specific match selects the route and the callback.
        module Along {u : (h : D) → F (R.nameOf d (s h))}
                     (old-slot : Sub D (Σ G (λ g → F (R.nameOf d g))) (λ h → s h , u h))
                     (match : (h : D) → PathP (λ i → F (T.clock (s h) i)) (u h) (v h)) where
          original = specialiseBody {Δ = Δ} (R.clause d) old-slot

          module AtReply (h : D) where
            arrival : R.destination d (s h , u h) ≡ R.destination after-change (s h , v h)
            arrival i = K.route-line (s h) i (match h i)

            effect : PathP (λ i → Program A (arrival i))
              (L.continuation d (s h) (u h)) (L.continuation after-change (s h) (v h))
            effect i = K.tail-line (s h) i (match h i)

            -- The whole saved packet traverses the actual recorded key path,
            -- with the delivered ticket marked in its moving answer fiber.
            marked-line :
              PathP (λ i → Σ[ header ∈ RC.Payload (x (s h)) A (T.clock (s h) i) ]
                           F (T.clock (s h) i))
                    (RC.packet d (s h) , u h)
                    (RC.packet after-change (s h) , v h)
            marked-line i = K.packet-line (s h) i , match h i

            -- Evaluate the two reconstituted source bodies over the route
            -- that this particular receipt actually selects.
            residual-line : PathP (λ i → Program A (arrival i))
              (denote original h) (denote resumed h)
            residual-line = subst2 (PathP (λ i → Program A (arrival i)))
              (sym (specialise-sound {Δ = Δ} (R.clause d) old-slot h))
              (sym (specialise-sound {Δ = Δ} (R.clause after-change) supplied h))
              effect

            module Continue (r : M.Run original h) where
              receipt-line = transport-filler (λ i → Play (residual-line i)) (M.encode original h r)
              run = M.decode resumed h (receipt-line i1)

              -- Read back a source run, including the dependent value at its
              -- final cut, after transport through this reopened callback.
              output : Path (Σ X A) (M.stop original h r , M.result original h r)
                                     (M.stop resumed h run , M.result resumed h run)
              output = adequate original r
                     ∙ (λ i → read (residual-line i) (receipt-line i))
                     ∙ cong (read (denote resumed h)) (sym (M.encode-decode resumed h (receipt-line i1)))
                     ∙ sym (adequate resumed run)
                where
                read : ∀ {z} (p : Program A z) → Play p → Σ X A
                read p t = M.P.end p t , M.P.value p t
                adequate : ∀ {cut} (b : Body Δ cut A) (t : M.Run b h) →
                  (M.stop b h t , M.result b h t) ≡ read (denote b h) (M.encode b h t)
                adequate b t i = M.stop-adequacy b h t i , M.result-adequacy b h t i

            run-equiv : M.Run original h ≃ M.Run resumed h
            run-equiv = M.run-adequacy original h
              ∙ₑ pathToEquiv (λ i → Play (residual-line i))
              ∙ₑ isoToEquiv (iso (M.decode resumed h) (M.encode resumed h)
                                 (M.decode-encode resumed h) (M.encode-decode resumed h))

            observations : ∀ {j} (Q : Σ X A → Type j) →
              (Σ[ r ∈ M.Run original h ] Q (M.stop original h r , M.result original h r)) ≃
              (Σ[ r ∈ M.Run resumed h ] Q (M.stop resumed h r , M.result resumed h r))
            observations Q = Σ-cong-equiv run-equiv (λ r → pathToEquiv (cong Q (Continue.output r)))

        module Recovered = Along recovered (λ h → K.Reply.received (s h) (v h))

        -- If both vats supply terms for their tickets, the witness that
        -- compares them is itself typed source code over the current cut.
        -- Its evaluation determines the particular path used in Along.
        module Archived {old : (h : D) → F (R.nameOf d (s h))}
                        (stored : Tm D (λ h → F (R.nameOf d (s h))) old) where
          carried = M.coe (evidence M.top) clock-proof stored
          Comparison : D → Type ℓ
          Comparison = λ h → M.meaning carried h ≡ v h

          module Certified {ok : (h : D) → Comparison h} (proof : Tm D Comparison ok) where
            checked : (h : D) → PathP (λ i → F (T.clock (s h) i)) (old h) (v h)
            checked h = toPathP (M.meaning proof h)

            module Replay = Along (cons σ stored) checked
