{-# OPTIONS --cubical --safe --guardedness #-}
module RequestConversion where

open import Cubical.Foundations.Prelude hiding (Sub; empty)
open import Cubical.Foundations.Transport using (transport⁻-fillerExt; subst⁻Subst; substSubst⁻)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
import ResidentLanguage
import SourceEquations
import ConversionWitness

module At {ℓ : Level} (X : Type ℓ) (F : X → Type ℓ) (gate : X → X → X) where
  open ResidentLanguage.Machine X F gate
  module L = SourceEquations.Laws X F gate
  module R = L.Request
  module W = ConversionWitness.Reify X F

  -- One dependent packet, still indexed by the particular request key.
  Payload : (x : X) (A : X → Type ℓ) → X → Type ℓ
  Payload x A q = Σ[ w ∈ F (gate x q) ] Σ[ r ∈ (F q → X) ] ((v : F q) → P.Program A (r v))

  enact : {x q : X} {A : X → Type ℓ} → Payload x A q → P.Program A x
  enact {q = q} (w , r , k) = P.call (q , w , r) k

  -- Inspect one protocol instruction, choosing the current cut for return.
  request-key : {A : X → Type ℓ} (z : X) → P.Program A z → X
  request-key z (P.ret _) = z
  request-key z (P.call (q , _ , _) _) = q

  module _ {G : Type ℓ} {Γ : Con G} {x : G → X} {A : X → Type ℓ} where
    packet : (d : L.Request {Γ = Γ} {x = x} {A = A}) (g : G) → Payload (x g) A (R.nameOf d g)
    packet d g = R.warrant d g , (λ v → R.destination d (g , v)) , L.continuation d g

    module Key (d : L.Request {Γ = Γ} {x = x} {A = A}) {q′ : G → X}
               (key′ : Tm G (λ _ → X) q′)
               {p : (g : G) → R.nameOf d g ≡ q′ g}
               (bridge : Tm G (λ g → R.nameOf d g ≡ q′ g) p) where
      forward : (g : G) → F (R.nameOf d g) → F (q′ g)
      forward g = subst F (p g)

      back : (g : G) → F (q′ g) → F (R.nameOf d g)
      back g = subst F (sym (p g))

      back-forward : (g : G) (v : F (R.nameOf d g)) → back g (forward g v) ≡ v
      back-forward g = subst⁻Subst F (p g)

      forward-back : (g : G) (v : F (q′ g)) → forward g (back g v) ≡ v
      forward-back g = substSubst⁻ F (p g)

      New = extend Γ (evidence key′)

      -- The new reply is the most recent variable. Reconstruct an old
      -- reply in that very environment before reopening the old clause.
      reply-sub : Sub (Σ G (λ g → F (q′ g))) (Σ G (λ g → F (R.nameOf d g)))
                     (λ z → fst z , back (fst z) (snd z))
      reply-sub = cons wk (coe (evidence top) (pathSym (inst bridge wk)) top)

      warrant-line : (g : G) → PathP (λ i → F (gate (x g) (p g i)))
                      (R.warrant d g) (subst (λ t → F (gate (x g) t)) (p g) (R.warrant d g))
      warrant-line g = subst-filler (λ t → F (gate (x g) t)) (p g) (R.warrant d g)

      -- The general machine accepts any gate, including a gate without
      -- an object-language type code. Reindex the existing typed warrant.
      new-permit : Tm G (λ g → F (gate (x g) (q′ g))) (λ g → warrant-line g i1)
      new-permit = transport (λ i → Tm G (λ g → F (gate (x g) (p g i))) (λ g → warrant-line g i)) (R.permit d)

      -- For a coded gate this version records an explicit resident coe.
      coded-permit : Ty (Σ G (λ _ → X)) (λ z → F (gate (x (fst z)) (snd z)))
                   → Tm G (λ g → F (gate (x g) (q′ g))) (λ g → warrant-line g i1)
      coded-permit gate-type = coe gate-type bridge (R.permit d)

      using-permit : Tm G (λ g → F (gate (x g) (q′ g))) (λ g → warrant-line g i1)
                   → L.Request {Γ = Γ} {x = x} {A = A}
      using-permit w = L.request key′ w (inst (R.route d) reply-sub)
                         (specialiseBody {Δ = New} (R.clause d) reply-sub)

      changed = using-permit new-permit

      old-at : (g : G) → PathP (λ i → F (p g i) → F (R.nameOf d g)) (λ v → v) (back g)
      old-at g = transport⁻-fillerExt (cong F (p g))

      route-line : (g : G) → PathP (λ i → F (p g i) → X)
                    (λ v → R.destination d (g , v)) (λ v → R.destination changed (g , v))
      route-line g i v = R.destination d (g , old-at g i v)

      tail-line : (g : G) → PathP (λ i → (v : F (p g i)) → P.Program A (route-line g i v))
                   (L.continuation d g) (L.continuation changed g)
      tail-line g = subst (PathP (λ i → (v : F (p g i)) → P.Program A (route-line g i v)) (L.continuation d g))
                    (funExt (λ v → sym (specialise-sound {Δ = New} (R.clause d) reply-sub (g , v))))
                    (λ i v → L.continuation d g (old-at g i v))

      pieces : (g : G) → L.Pieces d changed g
      pieces g = p g , warrant-line g , route-line g , tail-line g

      packet-line : (g : G) → PathP (λ i → Payload (x g) A (p g i)) (packet d g) (packet changed g)
      packet-line g i = warrant-line g i , route-line g i , tail-line g i

      program-path : (g : G) → denote (L.asking d) g ≡ denote (L.asking changed) g
      program-path g i = P.call (p g i , warrant-line g i , route-line g i) (tail-line g i)

      exact-clock : (g : G) → cong (request-key (x g)) (program-path g) ≡ p g
      exact-clock g = refl

      module Reply (g : G) (v : F (q′ g)) where
        received : PathP (λ i → F (p g i)) (back g v) v
        received i = subst-filler F (sym (p g)) v (~ i)

        clock : R.destination d (g , back g v) ≡ R.destination changed (g , v)
        clock i = route-line g i (received i)

        callback : PathP (λ i → P.Program A (clock i))
                    (L.continuation d g (back g v)) (L.continuation changed g v)
        callback i = tail-line g i (received i)

        module Receipt (r : P.Play (L.continuation d g (back g v))) where
          continued : PathP (λ i → P.Play (callback i)) r (transport (λ i → P.Play (callback i)) r)
          continued = transport-filler (λ i → P.Play (callback i)) r

          stop-line : P.end (callback i0) r ≡ P.end (callback i1) (continued i1)
          stop-line i = P.end (callback i) (continued i)
          value-line : PathP (λ i → A (stop-line i)) (P.value (callback i0) r) (P.value (callback i1) (continued i1))
          value-line i = P.value (callback i) (continued i)

      runs : (g : G) → Run (L.asking d) g ≃ Run (L.asking changed) g
      runs g = compEquiv (run-adequacy (L.asking d) g)
               (compEquiv (pathToEquiv (λ i → P.Play (program-path g i))) (invEquiv (run-adequacy (L.asking changed) g)))

      module Replay (g : G) (ρ : Run (L.asking d) g) where
        play-line = transport-filler (λ i → P.Play (program-path g i)) (encode (L.asking d) g ρ)

        replay : Run (L.asking changed) g
        replay = decode (L.asking changed) g (play-line i1)

        first-reply : PathP (λ i → F (p g i)) (fst ρ) (fst replay)
        first-reply i = fst (play-line i)

        replay-uses-forward : forward g (fst ρ) ≡ fst replay
        replay-uses-forward = fromPathP first-reply

        private
          play-result : (j : P.Program A (x g)) → P.Play j → Σ X A
          play-result j r = P.end j r , P.value j r

          adequacy : (b : Body Γ x A) (r : Run b g) →
                     (stop b g r , result b g r) ≡ play-result (denote b g) (encode b g r)
          adequacy b r i = stop-adequacy b g r i , result-adequacy b g r i

        -- The equality of dependent pairs exposes both the final world
        -- and the returned value at exactly that moving world.
        result-over-clock : Path (Σ X A) (stop (L.asking d) g ρ , result (L.asking d) g ρ)
                                         (stop (L.asking changed) g replay , result (L.asking changed) g replay)
        result-over-clock = adequacy (L.asking d) ρ
                          ∙ (λ i → play-result (program-path g i) (play-line i))
                          ∙ sym (cong (play-result (program-path g i1)) (encode-decode (L.asking changed) g (play-line i1)))
                          ∙ sym (adequacy (L.asking changed) replay)

    module Chain (d : L.Request {Γ = Γ} {x = x} {A = A}) {y z : G → X}
                 (ky : Tm G (λ _ → X) y) (kz : Tm G (λ _ → X) z)
                 {p : (g : G) → R.nameOf d g ≡ y g} {q : (g : G) → y g ≡ z g}
                 (b : Tm G (λ g → R.nameOf d g ≡ y g) p) (c : Tm G (λ g → y g ≡ z g) q) where
      module First = Key d ky b
      module Twice = Key First.changed kz c
      module Once = Key d kz (pathThen b c)

      staged : (g : G) → PathP (λ i → Payload (x g) A ((p g ∙ q g) i)) (packet d g) (packet Twice.changed g)
      staged g = compPathP' {B = Payload (x g) A} {p = p g} {q = q g} (First.packet-line g) (Twice.packet-line g)

      -- Endpoints and the complete lifting paths agree *together*, over this
      -- particular composite clock. No proposition assumption on replies.
      compose : (g : G) → Path (singlP (λ i → Payload (x g) A ((p g ∙ q g) i)) (packet d g))
                              (packet Twice.changed g , staged g) (packet Once.changed g , Once.packet-line g)
      compose g = isPropSinglP _ _

      same-packet : (g : G) → packet Twice.changed g ≡ packet Once.changed g
      same-packet g = cong fst (compose g)

      staged-program : (g : G) → denote (L.asking d) g ≡ denote (L.asking Twice.changed) g
      staged-program g i = enact {q = (p g ∙ q g) i} (staged g i)

      -- The dependent packet composition induces ordinary composition
      -- of the two observed protocol paths, including the middle state.
      sequential : (g : G) → First.program-path g ∙ Twice.program-path g ≡ staged-program g
      sequential g = cong fst (isPropSinglP
        {A = λ j → denote (L.asking d) g ≡ Twice.program-path g j} {a = First.program-path g}
        (_ , compPath-filler (First.program-path g) (Twice.program-path g))
        (staged-program g , λ j i →
          enact {q = compPath-filler (p g) (q g) j i}
            (compPathP'-filler {B = Payload (x g) A} {p = p g} {q = q g}
                               (First.packet-line g) (Twice.packet-line g) j i)))

      program-compose : (g : G) →
        PathP (λ j → denote (L.asking d) g ≡ enact {q = z g} (same-packet g j))
              (First.program-path g ∙ Twice.program-path g) (Once.program-path g)
      program-compose g = subst
        (λ start → PathP (λ j → denote (L.asking d) g ≡ enact {q = z g} (same-packet g j))
                         start (Once.program-path g))
        (sym (sequential g)) (λ j i → enact {q = (p g ∙ q g) i} (snd (compose g j) i))

    module Square (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                  (ky : Tm G (λ _ → X) y) {p q : (g : G) → R.nameOf d g ≡ y g}
                  (b : Tm G (λ g → R.nameOf d g ≡ y g) p)
                  (c : Tm G (λ g → R.nameOf d g ≡ y g) q)
                  (h : (g : G) → p g ≡ q g) where
      module One = Key d ky b
      module Other = Key d ky c

      coherent : (g : G) → PathP (λ j → singlP (λ i → Payload (x g) A (h g j i)) (packet d g))
                             (packet One.changed g , One.packet-line g) (packet Other.changed g , Other.packet-line g)
      coherent g = toPathP (isPropSinglP _ _)

      program-square : (g : G) → PathP (λ j → denote (L.asking d) g ≡
                              enact {q = y g} (fst (coherent g j))) (One.program-path g) (Other.program-path g)
      program-square g j i = enact {q = h g j i} (snd (coherent g j) i)

    -- The original presentation's conversion constructors all act on
    -- requests. Their soundness proof selects the path in each environment.
    module Converted (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                     (ky : Tm G (λ _ → X) y) (e : Conv G (R.key d) ky) where
      open Key d ky (W.reflect e) public

      source-equation : (g : G) → program-path g ≡
        L.demand-key-conv d changed e warrant-line route-line tail-line g
      source-equation g = refl

    module Authored (d : L.Request {Γ = Γ} {x = x} {A = A}) {y : G → X}
                    (ky : Tm G (λ _ → X) y) (e : W.Derivation (R.key d) ky) where
      open Key d ky (W.program e) public
