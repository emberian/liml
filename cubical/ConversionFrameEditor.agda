{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameEditor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; invEq; invEquiv; _∙ₑ_)
open import Cubical.Foundations.Equiv.Properties using (equivAdjointEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit.Base using (Unit*; tt*)
import ConversionFrameRequest
import ConversionSyntaxReflected as Reflected
import EditedFrontier

module Over {ℓ} (Atom : Type ℓ) (Edge : Atom → Atom → Type ℓ) where
  module Source = Reflected.Source Atom Edge

  module Run {m} (G : Source.O.Ground m) where
    module R = Source.Run G
    module E = EditedFrontier.At R.signature
    module P = E.P
    module C = E.C
    open Source.O.Ground G using (World; Ticket; policy)
    module Requests = ConversionFrameRequest.Requests World Ticket policy

    -- A query can change connected component. Its actual answer must
    -- justify a crossing. Travel already carries the chosen path.
    Step : ∀ {x} (o : R.Op x) → R.Response x o → Type m
    Step {x} (R.query tag o) v = x ≡ R.advance x (R.query tag o) v
    Step (R.travel y p) _ = Unit*

    leg : ∀ {x} (o : R.Op x) (v : R.Response x o) → Step o v → x ≡ R.advance x o v
    leg (R.query _ _) _ p = p
    leg (R.travel _ p) _ _ = p

    Certified : ∀ {a x} {A : World → Type a} (n : ℕ) (p : P.Program A x) →
                C.Trace n p → Type m
    Certified zero p s = Unit*
    Certified (suc n) (P.ret _) s = Unit*
    Certified (suc n) (P.call o f) (v , s) = Step o v × Certified n (f v) s

    clock : ∀ {a x} {A : World → Type a} (n : ℕ) (p : P.Program A x)
            (s : C.Trace n p) → Certified n p s → x ≡ fst (C.after n p s)
    clock zero p s _ = refl
    clock (suc n) (P.ret _) s _ = refl
    clock (suc n) (P.call o f) (v , s) (h , hs) = leg o v h ∙ clock n (f v) s hs

    module Packets {d} (issuer : World) (A : World → Type m)
                   (Audit : (q : World) → Requests.R.Payload issuer A q → Type d) where
      module D = Requests.At issuer A Audit
      module F = D.Frame

      -- Issue the stored request through either reflected channel. Its caller
      -- supplies the answer at the saved key and runs that answer's callback.
      issue : Reflected.Channel → F.Point → P.Program A issuer
      issue tag b = P.call (R.query tag (fst b , D.warrant b , D.destination b))
                           (λ v → R.existing (D.callback b v))

      source-action : (b : F.Point) → issue Reflected.instrument b ≡ R.existing (D.send b)
      source-action b = refl

      From : F.Point → World → Type _
      From a y = Σ[ e ∈ D.Decorated y ] F.Trip a (y , e)

      carried : (a : F.Point) {y : World} → fst a ≡ y → From a y
      carried a p = subst D.Decorated p (snd a) , p , subst-filler D.Decorated p (snd a)

      -- An editor can return any certified suffix. The following interpreter
      -- makes one directly from the effects of a resident, retaining its result.
      module Reports {v} (B : World → Type v) where
        Report : F.Point → World → Type _
        Report a y = Σ[ result ∈ B y ] From a y

        Routed : ∀ {x} → P.Program B x → Type m
        Routed (P.ret _) = Unit*
        Routed (P.call o f) = (v : P.Answer _ o) → Step o v × Routed (f v)

        record-run : (a : F.Point) {x : World} → fst a ≡ x →
                     (p : P.Program B x) → Routed p → P.Program (Report a) x
        record-run a past (P.ret z) h = P.ret (z , carried a past)
        record-run a past (P.call o f) h = P.call o λ v →
          record-run a (past ∙ leg o v (fst (h v))) (f v) (snd (h v))

        erase : (a : F.Point) {x : World} (past : fst a ≡ x)
                (p : P.Program B x) (h : Routed p) →
          P.bind (record-run a past p h) (λ _ z → P.ret (fst z)) ≡ p
        erase a past (P.ret z) h = refl
        erase a past (P.call o f) h i = P.call o λ v →
          erase a (past ∙ leg o v (fst (h v))) (f v) (snd (h v)) i

        -- Inverting this equivalence recovers the suffix at the actual cut
        -- while keeping the destination packet and the editor's result.
        attach : ∀ {a b} → F.Trip a b → (Σ World (Report b)) ≃ (Σ World (Report a))
        attach past = Σ-cong-equiv-snd λ y → Σ-cong-equiv-snd λ z →
                      Σ-cong-equiv-snd λ e → F.After.prepend past (y , e)

      module Capture {u} {U : World → Type u} (a : F.Point)
                     (n : ℕ) (body : P.Program U (fst a))
                     (cert : (s : C.Trace n body) → Certified n body s) where
        module Seen = E.Seen (From a)
        captured : Seen.Instrument U
        Seen.Instrument.start captured = fst a
        Seen.Instrument.body captured = body
        Seen.Instrument.depth captured = n
        Seen.Instrument.expose captured s = carried a (clock n body s (cert s))
        module I = Seen.Instrument captured

      module ReflectedCut {Γ x t} (script : Source.Code Γ x t) (γ : R.M.Env Γ)
                          (packet : D.Decorated (R.M.val-key x γ)) (n : ℕ)
                          (cert : (s : C.Trace n (R.run script γ)) → Certified n (R.run script γ) s)
                          = Capture (R.M.val-key x γ , packet) n (R.run script γ) cert

      module Edit {u v} {U : World → Type u} {a : F.Point}
                  (instrument : E.Seen.Instrument (From a) U) (B : World → Type v) where
        module I = E.Seen.Instrument instrument
        open Reports B
        Editor = (y : World) (visible : From a y) → P.Program (Report (y , fst visible)) y

        routed-editor : ((y : World) (h : From a y) →
                          Σ[ p ∈ P.Program B y ] Routed p) → Editor
        routed-editor select y h = record-run (y , fst h) refl
                                     (fst (select y h)) (snd (select y h))

        module Using (k : Editor) where
          install : (y : World) → From a y → P.Program (Report a) y
          install y h = P.bind (k y h) λ z r →
            P.ret (fst r , fst (snd r) , F.join (snd h) (snd (snd r)))

          edited = I.intervene install

          -- A restricted resident can have zero, one or several receipts
          -- for the recovered suffix. Retain its fibers, including their paths.
          Realizes : Σ World (Report a) → Type _
          Realizes target = Σ[ s ∈ I.Histories ]
            let y , h = I.frame s in
            fiber (C.readAt (k y h)) (invEq (attach (snd h)) target)

          -- Reopen a requested complete trip at the midpoint actually reached
          -- by this receipt, carrying its endpoint identification into the seal.
          checkpoint : (target : Σ World (Report a)) (w : Realizes target) →
            let y , h = I.frame (fst w) in
            F.Paused (y , fst h) (snd (snd (snd target)))
          checkpoint target (s , r , match) =
            subst (λ (out : Σ World (Report a)) → F.Paused mid (snd (snd (snd out))))
                  (fst (equivAdjointEquiv (attach (snd h))) match)
                  (snd h , snd (snd (P.value (k y h) r)) , refl)
            where
            y = fst (I.frame s)
            h = snd (I.frame s)
            mid = y , fst h

          exact : (target : Σ World (Report a)) →
                  fiber (C.readAt edited) target ≃ Realizes target
          exact target = E.edit-runs I.depth I.body (λ s → install (fst (I.frame s)) (snd (I.frame s)))
                                     (_≡ target) ∙ₑ Σ-cong-equiv-snd local
            where
            local : (s : I.Histories) → let y , h = I.frame s in
              C.Obs (install y h) (_≡ target) ≃
              fiber (C.readAt (k y h)) (invEq (attach (snd h)) target)
            local s = invEquiv (C.Subsequent.pasting _ (_≡ target) (k y h))
                    ∙ₑ Σ-cong-equiv-snd (λ r →
                         isoToEquiv (iso snd (tt* ,_) (λ _ → refl) (λ _ → refl))
                         ∙ₑ invEquiv (equivAdjointEquiv (attach (snd h))))
              where
              y = fst (I.frame s)
              h = snd (I.frame s)

      module Compare {u u′ v} {U : World → Type u} {U′ : World → Type u′} (a : F.Point)
                     (left : E.Seen.Instrument (From a) U) (right : E.Seen.Instrument (From a) U′)
                     (B : World → Type v) where
        module L = Edit left B
        module R′ = Edit right B
        open Reports B using (Report)

        -- A menu may contain just the source-definable edits or a single
        -- resident. The converse probes only the selected edit's returned frame.
        module Menu {j} (Choice : Type j) (choose : Choice → L.Editor) where
          module Pair (i : Choice) where
            module L′ = L.Using (choose i)
            module R″ = R′.Using (choose i)
            module H = C.Boundary.Replace (Report a) L′.edited R″.edited

          Same = (i : Choice) (target : Σ World (Report a)) →
                 Pair.L′.Realizes i target ≃ Pair.R″.Realizes i target

          sound : Same → (i : Choice) → ∀ {v′ q} {V : World → Type v′}
            (next : (z : World) → Report a z → P.Program V z) (Q : Σ World V → Type q) →
            C.Obs (P.bind (Pair.L′.edited i) next) Q ≃ C.Obs (P.bind (Pair.R″.edited i) next) Q
          sound same i = Pair.H.contextual i λ t → Pair.L′.exact i t ∙ₑ same i t ∙ₑ invEquiv (Pair.R″.exact i t)

          complete : ((i : Choice)
            (next : (z : World) → Report a z → P.Program (Report a) z)
            (Q : Σ World (Report a) → Type (ℓ-max m (ℓ-max d v))) →
            C.Obs (P.bind (Pair.L′.edited i) next) Q ≃ C.Obs (P.bind (Pair.R″.edited i) next) Q) → Same
          complete contexts i t = invEquiv (Pair.L′.exact i t) ∙ₑ
                                  Pair.H.complete i (contexts i) t ∙ₑ Pair.R″.exact i t

      -- Returning a pin makes the measured itinerary a based loop. A path
      -- in the total handoff space alone lets the terminal world move.
      module Roundtrip (a : F.Point) (o : R.M.P.Command (fst a)) where
        home = fst a
        Pin : World → Type m
        Pin = λ y → y ≡ home
        module T = Reports Pin

        module Via (outgoing : (v : R.M.P.Answer home o) → home ≡ R.M.P.next home o v)
                   (back : (v : R.M.P.Answer home o) → R.M.P.next home o v ≡ home) where
          script : R.L.Script Pin home
          script = R.L.request (R.query Reflected.editor o) λ v →
                   R.L.request (R.travel home (back v)) λ _ → R.L.pure refl

          recorded = T.record-run a refl (R.L.normal script) (λ v → outgoing v , λ _ → tt* , tt*)

          read : Σ World (T.Report a) → home ≡ home
          read (_ , pin , e , path , _) = path ∙ pin

          route-readback : (v : R.M.P.Answer home o) →
            read (C.readAt recorded (v , tt* , tt*)) ≡ outgoing v ∙ back v
          route-readback v = sym (rUnit _) ∙ cong (_∙ back v) (sym (lUnit (outgoing v)))

-- An ordinary answered request can cross components. Its finite prefix
-- exists, while a captured conversion along that prefix has no route.
module Disconnected where
  open import Cubical.Data.Bool using (Bool; false; true; false≢true)
  open import Cubical.Data.Empty.Base using (⊥)
  open import Cubical.Data.Unit.Base using (Unit; tt)
  module O = Over Unit (λ _ _ → Unit)
  ground : O.Source.O.Ground ℓ-zero
  ground = record { World = Bool ; Ticket = λ _ → Unit ; policy = λ _ q → q
                  ; point = λ _ → false ; edge = λ _ _ _ → refl }
  module X = O.Run ground

  request : X.P.Program (λ _ → Unit) false
  request = X.P.call (X.R.query Reflected.instrument (false , tt , λ _ → true)) (λ _ → X.P.ret tt)

  answered : X.C.Trace 1 request
  answered = tt , tt*

  unreachable-route : X.Certified 1 request answered → ⊥
  unreachable-route h = false≢true (fst h)
