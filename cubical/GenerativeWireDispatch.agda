{-# OPTIONS --cubical --safe --guardedness #-}
module GenerativeWireDispatch where

open import Cubical.Foundations.Prelude hiding (Sub)
import PureLambdaSyntax as L
import GenerativeTelescope as G
import GenerativeAnnotatedScope as P
import GenerativeAnnotatedMap as M
import GenerativeWireShipment as Wire
import GenerativeAnnotation as N
import GenerativeAnnotationCheck as C
import GenerativeAnnotationWarrants
import GenerativeArgumentWarrants
import GenerativeEnvironmentStore
import GenerativeEnvironmentMap

module Model {ℓ} (Key Ticket : Type ℓ) (Answers : Key → Ticket → Type ℓ) where
  module Args = GenerativeArgumentWarrants.Model Key Ticket Answers using (slots)
  module Value = GenerativeAnnotationWarrants.Model Key Ticket Answers using (receipts; module W)
  module Store = GenerativeEnvironmentStore.Model Key Ticket Answers using (store)
  module Run = GenerativeEnvironmentMap.Model Key Ticket Answers using (execute)
  module W = Value.W
  module I = W.I
  module B = W.B
  module D = W.D

  -- Reopen the actual cut map classified by the paid variable entries.
  -- Its equality includes the environment tracking paths carried by I.Map.
  module At {Γ Δ a} (c : Wire.Code Γ Δ a) where
    open Wire.Code c
    S = P.scope origin
    U = P.scope destination
    Ω = Store.store S
    Ψ = Store.store U
    σ : L.Sub Γ Δ
    σ = M.terms operands
    Accept = M.Accepted (Wire.shipment c)
    family = B.family Ω (N.inferred S program)

    module Loaded (h : Accept) where
      V = P.valid origin (fst (fst h))
      X = P.valid destination (fst (snd h))
      okay = snd (fst h)
      paid = snd (snd h)

      route : I.Map Ω Ψ
      route = Run.execute {s = S} {u = U} σ (M.formMap operands V X paid)

      local : I.Typed {Ω = Ω} family
      local = N.term program , (λ { (ρ , η) → W.evalW (C.typing V program okay) ρ η })

      replay : I.Typed {Ω = Ψ} (I.pull route family)
      replay = I.substitute {A = family} route local

    module Compare (h k : Accept) where
      module Left = Loaded h
      module Right = Loaded k

      routes : Left.route ≡ Right.route
      routes i .I.syntax-map v = σ v
      routes i .I.on (δ , η) = D.subEnv σ δ , (λ v → transport
        (B.sub-family σ (G.lookup S v) δ (D.subEnv σ δ) (λ _ → refl) (D.eval (σ v) δ))
        (Args.slots operands Left.V Right.V Left.X Right.X Left.paid Right.paid v δ η i))
      routes i .I.tracks (δ , η) = refl

      bodies : Left.local ≡ Right.local
      bodies i = N.term program , (λ { (ρ , η) →
        Value.receipts program Left.V Right.V Left.okay Right.okay ρ η i })

      -- Rechecking also preserves the term and its evidence after the
      -- resident consumes the independently reconstructed substitution.
      replays : PathP (λ i → I.Typed {Ω = Ψ} (I.pull (routes i) family)) Left.replay Right.replay
      replays i = I.substitute {A = family} (routes i) (bodies i)

    Replay : Type ℓ
    Replay = Σ[ m ∈ I.Map Ω Ψ ] I.Typed {Ω = Ψ} (I.pull m family)

    execute : Accept → Replay
    execute h = Loaded.route h , Loaded.replay h

    agreement : (h k : Accept) → execute h ≡ execute k
    agreement h k i = Compare.routes h k i , Compare.replays h k i

  -- The two receivers can even produce different parse witnesses. Exact
  -- re-encoding fixes the decoded syntax, so the map, scoped result and
  -- computed evidence coincide over the induced identification of scopes.
  independent : (w : Wire.Message) (r s : Wire.Receipt w) →
    let p = Wire.unique (fst r) (fst s) (fst (snd r) ∙ sym (fst (snd s))) in
    PathP (λ i → At.Replay (p i))
      (At.execute (fst r) (snd (snd r))) (At.execute (fst s) (snd (snd s)))
  independent w (c , p , h) (d , q , k) = J
    (λ e u → (s : At.Accept e) → PathP (λ i → At.Replay (u i)) (At.execute c h) (At.execute e s))
    (At.agreement c h) (Wire.unique c d (p ∙ sym q)) k
