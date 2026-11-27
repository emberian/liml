{-# OPTIONS --cubical --safe --guardedness #-}
module ProtocolInitiality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Unit.Base using (tt*)
open import ResidentProtocol

-- The displayed carrier may depend on the world and on the entire open
-- program. An interpreter consists of a section and its two supplied paths
-- for the constructors. Equalities between interpreters must relate all
-- three fields, even when the carrier has higher paths.
module Initiality {w c r a b : Level} (S : Signature w c r)
                  (A : Signature.World S → Type a) where
  open Protocol S

  module Displayed (D : (x : World) → Program A x → Type b)
                   (pure : {x : World} (z : A x) → D x (ret z))
                   (handle : {x : World} (o : Command x)
                             (f : (v : Answer x o) → Program A (next x o v))
                             → ((v : Answer x o) → D (next x o v) (f v))
                             → D x (call o f)) where

    record Section : Type (ℓ-max w (ℓ-max c (ℓ-max r (ℓ-max a b)))) where
      field
        run : {x : World} (p : Program A x) → D x p
        returns : {x : World} (z : A x) → run (ret z) ≡ pure z
        calls : {x : World} (o : Command x)
                (f : (v : Answer x o) → Program A (next x o v))
                → run (call o f) ≡ handle o f (λ v → run (f v))

    open Section

    ind : {x : World} (p : Program A x) → D x p
    ind (ret z) = pure z
    ind (call o f) = handle o f (λ v → ind (f v))

    canonical : Section
    run canonical = ind
    returns canonical z = refl
    calls canonical o f = refl

    module _ (m : Section) where
      -- The diagonal of this composition square connects the two
      -- evaluations. The rest of the very same square transports the
      -- user's original computation law to the canonical one.
      compare : {x : World} (p : Program A x) → run m p ≡ ind p
      compare (ret z) = returns m z
      compare (call o f) i =
        compPath-filler (calls m o f)
          (λ j → handle o f (λ v → compare (f v) j)) i i

      coherent : m ≡ canonical
      run (coherent i) p = compare p i
      returns (coherent i) z j = returns m z (i ∨ j)
      calls (coherent i) o f j =
        compPath-filler (calls m o f)
          (λ h → handle o f (λ v → compare (f v) h)) i (i ∨ j)

    sections-contractible : isContr Section
    sections-contractible = canonical , λ m → sym (coherent m)

  module Algebras (M : World → Type b)
                  (pure : {x : World} → A x → M x)
                  (handle : {x : World} (o : Command x)
                            → ((v : Answer x o) → M (next x o v)) → M x) where

    module Hom = Displayed (λ x _ → M x) pure (λ o _ → handle o)

    protocol-homotopy-initial : isContr Hom.Section
    protocol-homotopy-initial = Hom.sections-contractible

    center-is-fold : {x : World} (p : Program A x)
                   → Hom.Section.run (fst protocol-homotopy-initial) p ≡ fold M pure handle p
    center-is-fold (ret z) = refl
    center-is-fold (call o f) i = handle o (λ v → center-is-fold (f v) i)

-- A new reply may have a genuinely new shape. A resident that reuses the
-- old continuation needs a reconstruction at *each* accepted new reply,
-- plus a path to the world in which the reconstructed case ran.
module ViewChange {ws cs rs wt ct rt a b : Level}
                  (S : Signature ws cs rs) (T : Signature wt ct rt)
                  (A : Signature.World S → Type a)
                  (B : Signature.World T → Type b) where
  private module Src = Protocol S
  private module Dst = Protocol T

  module Along (world : Src.World → Dst.World)
               (command : (x : Src.World) → Src.Command x → Dst.Command (world x))
               (rebuild : (x : Src.World) (o : Src.Command x)
                          → Dst.Answer (world x) (command x o) → Src.Answer x o)
               (square : (x : Src.World) (o : Src.Command x)
                         (v : Dst.Answer (world x) (command x o))
                         → world (Src.next x o (rebuild x o v))
                         ≡ Dst.next (world x) (command x o) v)
               (result : (x : Src.World) → A x → B (world x)) where

    Carrier : Src.World → Type (ℓ-max wt (ℓ-max ct (ℓ-max rt b)))
    Carrier x = Dst.Program B (world x)

    emit : {x : Src.World} → A x → Carrier x
    emit {x} z = Dst.ret (result x z)

    push : {x : Src.World} (o : Src.Command x)
           → ((v : Src.Answer x o) → Carrier (Src.next x o v)) → Carrier x
    push {x} o k = Dst.call (command x o)
      (λ v → Dst.move {A = B} (square x o v) (k (rebuild x o v)))

    module H = Initiality.Algebras S A Carrier emit push

    change : {x : Src.World} → Src.Program A x → Carrier x
    change = Src.fold Carrier emit push

    implementation : H.Hom.Section
    H.Hom.Section.run implementation = change
    H.Hom.Section.returns implementation z = refl
    H.Hom.Section.calls implementation o f = refl

    unique-change : (m : H.Hom.Section) → m ≡ implementation
    unique-change m = sym (paths m) ∙ paths implementation
      where paths = snd H.protocol-homotopy-initial

    -- Pull back the actual receipt too. Substituting only the old answer
    -- would leave its tail in the wrong program and potentially the wrong world.
    pull-play : {x : Src.World} (p : Src.Program A x) → Dst.Play (change p) → Src.Play p
    pull-play (Src.ret z) _ = tt*
    pull-play {x} (Src.call o k) (v , ρ) =
      r , pull-play (k r) (transport (λ i → Dst.Play (q (~ i))) ρ)
      where
      r = rebuild x o v
      q = subst-filler (Dst.Program B) (square x o v) (change (k r))

    end-square : {x : Src.World} (p : Src.Program A x) (ρ : Dst.Play (change p))
               → world (Src.end p (pull-play p ρ)) ≡ Dst.end (change p) ρ
    end-square (Src.ret z) ρ = refl
    end-square {x} (Src.call o k) (v , ρ) =
      end-square (k r) (tail i1) ∙ (λ i → Dst.end (q i) (tail (~ i)))
      where
      r = rebuild x o v
      q = subst-filler (Dst.Program B) (square x o v) (change (k r))
      tail = transport-filler (λ i → Dst.Play (q (~ i))) ρ

    value-square : {x : Src.World} (p : Src.Program A x) (ρ : Dst.Play (change p))
                 → PathP (λ i → B (end-square p ρ i))
                     (result (Src.end p (pull-play p ρ)) (Src.value p (pull-play p ρ)))
                     (Dst.value (change p) ρ)
    value-square (Src.ret z) ρ = refl
    value-square {x} (Src.call o k) (v , ρ) =
      compPathP' {B = B} {p = end-square (k r) (tail i1)}
        {q = λ i → Dst.end (q i) (tail (~ i))}
        (value-square (k r) (tail i1)) (λ i → Dst.value (q i) (tail (~ i)))
      where
      r = rebuild x o v
      q = subst-filler (Dst.Program B) (square x o v) (change (k r))
      tail = transport-filler (λ i → Dst.Play (q (~ i))) ρ
