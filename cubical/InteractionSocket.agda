{-# OPTIONS --cubical --safe --guardedness #-}
module InteractionSocket where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true)
open import Cubical.Data.Empty using (⊥)
open import InteractionMachine
import ResidentProtocol as RP
open RP using (Signature)
open Signature

module Socket {ℓ} (S T : Signature ℓ ℓ ℓ) where
  -- The receiver sees a T offer. One replacement can preserve the inner
  -- object across every private source world. Another sends a complete
  -- suspended source component, together with its specific active wire.
  data Patch (t : World T) : Type ℓ where
    reroute : ((s : World S) → Wire S T s t) → Patch t
    plant : (s : World S) → Live S s → Wire S T s t → Patch t

  interface : Signature ℓ ℓ ℓ
  World interface = World T
  Command interface = Command T
  Answer interface t o = Answer T t o ⊎ Patch t
  next interface t o (inl a) = next T t o a
  next interface t o (inr edit) = t

  mounted : ∀ {s t} → Live S s → Wire S T s t → Live interface t
  offer (mounted m w) = publish w (offer m)
  react (mounted m w) (inl a) =
    mounted (react m (route w (offer m) a)) (rewire w (offer m) a)
  react (mounted {s} m w) (inr (reroute select)) = mounted m (select s)
  react (mounted m w) (inr (plant s' m' w')) = mounted m' w'

  -- A client using the pre-upgrade protocol cannot issue patch messages.
  -- The ordinary client sees the very same ongoing behavior at every cut.
  client : (t : World T) → Wire interface T t t
  publish (client t) o = o
  route (client t) o a = inl a
  rewire (client t) o a = client (next T t o a)

  compatible : ∀ {s t} (m : Live S s) (w : Wire S T s t)
    → attach (client t) (mounted m w) ≡ attach w m
  offer (compatible m w i) = publish w (offer m)
  react (compatible m w i) a = compatible (react m (route w (offer m) a))
                                         (rewire w (offer m) a) i

  -- A first-class reply may contain the entire component that the
  -- resident installs. The world at that reply determines its type.
  mobile : World T → Type ℓ
  mobile t = Σ[ s ∈ World S ] Live S s × Wire S T s t

  private module Host = RP.Protocol interface
  private module Loader = Install interface

  boot : ∀ {t} → Host.Program mobile t → Live interface t
  boot p = Loader.prefix p (λ _ u → mounted (u .snd .fst) (u .snd .snd))

  boot-return : ∀ {t} (u : mobile t)
    → boot (Host.ret u) ≡ mounted (u .snd .fst) (u .snd .snd)
  offer (boot-return u i) = offer (mounted (u .snd .fst) (u .snd .snd))
  react (boot-return u i) a = react (mounted (u .snd .fst) (u .snd .snd)) a

-- An observer receives just a button. The private source expects a bit.
-- Each route changes its own private selection after a click. Both
-- starts have *the same source object*, external world and rendered UI.
module Button where
  cell button : Signature ℓ-zero ℓ-zero ℓ-zero
  World cell = Unit
  Command cell _ = Bool
  Answer cell _ _ = Bool
  next cell _ _ _ = tt
  World button = Unit
  Command button _ = Bool
  Answer button _ _ = Unit
  next button _ _ _ = tt

  store : Bool → Live cell tt
  offer (store x) = x
  react (store x) a = store a

  choose : Bool → Wire cell button tt tt
  publish (choose b) o = o
  route (choose b) o _ = b
  rewire (choose b) o _ = choose (not b)

  module UI = Socket cell button
  screen : Bool → Live UI.interface tt
  screen b = UI.mounted (store false) (choose b)

  same-frame : offer (screen false) ≡ offer (screen true)
  same-frame = refl

  after-click : Live UI.interface tt → Bool
  after-click m = offer (react m (inl tt))

  different-reactions : screen false ≡ screen true → ⊥
  different-reactions h = false≢true (cong after-click h)

  snapshot-insufficient : (restore : Bool → Live UI.interface tt)
     → ((b : Bool) → restore (offer (screen b)) ≡ screen b) → ⊥
  snapshot-insufficient restore law = different-reactions (sym (law false) ∙ law true)

  -- These messages contain active routing behavior. A captured
  -- component can even replace the one currently processing the event.
  switch-preserves-source : {b : Bool} → (m : Live cell tt)
     → react (UI.mounted m (choose b)) (inr (UI.reroute (λ _ → choose (not b))))
         ≡ UI.mounted m (choose (not b))
  switch-preserves-source m = refl

  planted-tail : (m : Live UI.interface tt) (b : Bool) →
    let edit = UI.plant tt (store true) (choose b)
    in (h : m ≡ screen false) → after-click (react m (inr edit)) ≡ b
  planted-tail m b h = cong (λ n → after-click (react n (inr (UI.plant tt (store true) (choose b))))) h
