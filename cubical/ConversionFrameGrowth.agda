{-# OPTIONS --cubical --safe --guardedness #-}
module ConversionFrameGrowth where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; fiber; _∙ₑ_; invEquiv; equivΠCod)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Functions.FunExtEquiv using (funExtDepEquiv)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; fiberProjEquiv)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push)
open import Cubical.Data.Empty.Base using (⊥)
import ConversionFrame
import FiberGrowth
import ResidentProtocol as RP

-- Both the callback and what may be observed of it can change. The seam in
-- the evidence runs over the particular seam chosen for the callback.
module Joint {o n r b e : Level} {Old : Type o} {New : Type n} {Rim : Type r}
             (left : Rim → Old) (right : Rim → New)
             (B : Pushout left right → Type b)
             (E : (z : Pushout left right) → B z → Type e) where
  module Bare = FiberGrowth.Growth left right B
  module Whole = FiberGrowth.Growth left right (λ z → Σ (B z) (E z))

  module Fixed (saved : Whole.Saved) where
    old : Bare.Saved
    old x = saved x .fst

    module Given (d : Bare.Residual old) where
      grown = Bare.extend old d
      module Proof = FiberGrowth.Growth left right (λ z → E z (grown z))

      kept : Proof.Saved
      kept x = saved x .snd

      Hole = Proof.Residual kept

    Repairs = Σ (Bare.Residual old) Given.Hole

    unpack : Whole.Residual saved → Repairs
    unpack (born , seam) = ((λ v → born v .fst) , (λ s i → seam s i .fst)) ,
                          ((λ v → born v .snd) , (λ s i → seam s i .snd))

    pack : Repairs → Whole.Residual saved
    pack ((born , seam) , (ev , together)) =
      (λ v → born v , ev v) , (λ s i → seam s i , together s i)

    exact : fiber Whole.restrict saved ≃ Repairs
    exact = Whole.growth-obligations saved ∙ₑ
            isoToEquiv (iso unpack pack (λ _ → refl) (λ _ → refl))

    -- Hold fixed the actual raw edit, including the paths of its callbacks.
    forget : fiber Whole.restrict saved → Bare.Residual old
    forget t = exact .fst t .fst

    over-edit : (d : Bare.Residual old) → fiber forget d ≃ Given.Hole d
    over-edit d = Σ-cong-equiv-fst {B = λ t → fst t ≡ d} exact ∙ₑ
                  invEquiv (fiberProjEquiv _ Given.Hole d)

module Resident {w c ans a : Level} (S : RP.Signature w c ans)
                (A : RP.Signature.World S → Type a) where
  module P = RP.Protocol S
  Branch = Σ P.World (P.Program A)
  Play : Branch → Type ans
  Play b = P.Play (snd b)

  module Chart {o n r q : Level} {Old : Type o} {New : Type n} {Rim : Type r}
               (left : Rim → Old) (right : Rim → New)
               (Q : (z : Pushout left right) (b : Branch) → Play b → Type q) where
    module J = Joint left right (λ _ → Branch) (λ z b → (ρ : Play b) → Q z b ρ)
    module On (saved : J.Whole.Saved) where
      module F = J.Fixed saved
      module Chosen (d : J.Bare.Residual F.old) where
        module G = F.Given d
        -- Matching final values does not identify two receipts. Check all
        -- receipt paths induced by this edit, with their actual endpoints.
        Coherent : G.Proof.Added → Type (ℓ-max r (ℓ-max ans q))
        Coherent fresh = (s : Rim) {u : Play (F.old (left s))} {v : Play (fst d (right s))}
          (t : PathP (λ i → Play (d .snd s i)) u v) →
          PathP (λ i → Q (push s i) (d .snd s i) (t i))
                (G.kept (left s) u) (fresh (right s) v)

        Evidence = Σ G.Proof.Added Coherent

        pointwise : G.Hole ≃ Evidence
        pointwise = Σ-cong-equiv-snd λ fresh → equivΠCod λ s → invEquiv
          (funExtDepEquiv {A = λ i → Play (d .snd s i)}
            {B = λ i ρ → Q (push s i) (d .snd s i) ρ}
            {f = G.kept (left s)} {g = fresh (right s)})

        evidence-of-edit : fiber F.forget d ≃ Evidence
        evidence-of-edit = F.over-edit d ∙ₑ pointwise

      reconstruct : fiber J.Whole.restrict saved ≃ Σ (J.Bare.Residual F.old) Chosen.Evidence
      reconstruct = F.exact ∙ₑ Σ-cong-equiv-snd Chosen.pointwise

  -- Archive is indexed by the key AND the warrant. A lifted path of both
  -- transports the archived callbacks and their evidence as a single family.
  module Frame {k h r q : Level} {Key : Type k} (Warrant : Key → Type h)
               (Replies : Σ Key Warrant → Type r)
               (Claim : (p : Σ Key Warrant) (v : Replies p) (b : Branch) → Play b → Type q) where
    module K = ConversionFrame.Paths Warrant
    Archive : K.Point → Type _
    Archive p = (v : Replies p) → Σ[ b ∈ Branch ] ((ρ : Play b) → Claim p v b ρ)

    module Paused {start mid : K.Point} (past : K.Trip start mid) (saved : Archive start) where
      route : start ≡ mid
      route i = past .fst i , past .snd i

      here : Archive mid
      here = subst Archive route saved

      carried : PathP (λ i → Archive (route i)) saved here
      carried = subst-filler Archive route saved

      -- The current check can inspect the entire warrant trip. It is
      -- discharged before a reply arrives. The retention witness may use
      -- the exact archived proof for each old receipt, at the new cut.
      module Edit {n b u t v : Level} {New : Type n} {Rim : Type b}
                  (left : Rim → Replies mid) (right : Rim → New)
                  (Check : K.Trip start mid → Type u)
                  (Now : Check past → (z : Pushout left right) (br : Branch) → Play br → Type t)
                  (Retain : (ok : Check past) (x : Replies mid) (ρ : Play (here x .fst))
                          → Claim mid x (here x .fst) ρ → Now ok (inl x) (here x .fst) ρ → Type v) where

        Retained : Check past → Type _
        Retained ok = (x : Replies mid) (ρ : Play (here x .fst)) →
          Σ (Now ok (inl x) (here x .fst) ρ) (Retain ok x ρ (here x .snd ρ))

        module Authorized (ok : Check past) (keep : Retained ok) where
          module C = Chart left right (Now ok)
          old : C.J.Whole.Saved
          old x = here x .fst , (λ ρ → keep x ρ .fst)
          module F = C.On old

          Image = fiber C.J.Whole.restrict old
          Due = Σ (C.J.Bare.Residual F.F.old) F.Chosen.Evidence

        Live = Σ[ ok ∈ Check past ] Σ (Retained ok) (Authorized.Image ok)
        Obligations = Σ[ ok ∈ Check past ] Σ (Retained ok) (Authorized.Due ok)

        classification : Live ≃ Obligations
        classification = Σ-cong-equiv-snd λ ok → Σ-cong-equiv-snd λ keep →
          Authorized.F.reconstruct ok keep

        revoked : (Check past → ⊥) → Live → ⊥
        revoked deny live = deny (live .fst)

-- Can a valuation that obtained warrants independently in each reply be
-- moved back across the suspended request? Its fiber consists exactly of
-- constantizations of the chosen warrants. The dependent certificates
-- have unique lifts over each such choice, even when they have higher paths.
module Issuance {z a e : Level} (Reply : Type z) (Warrant : Type a)
                (Cert : Reply → Warrant → Type e) where
  Before = Σ[ w ∈ Warrant ] ((x : Reply) → Cert x w)
  After = (x : Reply) → Σ Warrant (Cert x)

  delay : Before → After
  delay (w , cert) x = w , cert x

  Uniform : After → Type _
  Uniform post = Σ[ w ∈ Warrant ] ((x : Reply) → w ≡ post x .fst)

  observe : (post : After) → fiber delay post → Uniform post
  observe post ((w , cert) , p) = w , (λ x i → p i x .fst)

  issue : (post : After) → Uniform post → fiber delay post
  issue post (w , same) = (w , (λ x → back x i0)) ,
                            (λ i x → same x i , back x i)
    where
    back : (x : Reply) → PathP (λ i → Cert x (same x i))
             (subst (Cert x) (sym (same x)) (post x .snd)) (post x .snd)
    back x i = subst-filler (Cert x) (sym (same x)) (post x .snd) (~ i)

  recover : (pre : Before) {post : After} (p : delay pre ≡ post) →
            issue post (observe post (pre , p)) ≡ (pre , p)
  recover (w , cert) = J (λ post p → issue post (observe post ((w , cert) , p)) ≡ ((w , cert) , p))
    (λ j → (w , (λ x → transportRefl (cert x) j)) ,
           (λ i x → w , transportRefl (cert x) (i ∨ j)))

  uniform-before : (post : After) → fiber delay post ≃ Uniform post
  uniform-before post = isoToEquiv (iso (observe post) (issue post) (λ _ → refl)
                                      (λ { (pre , p) → recover pre p }))

open import Cubical.Data.Bool using (Bool; false; true; true≢false)
open import Cubical.Data.Unit.Base using (Unit; tt)

-- A disjoint arrival exposes the quantifier order. The old callback has
-- a valid ticket. Every reply in the grown chart still has a valid ticket.
-- No ticket can be issued for this chart before the resident receives a reply.
module NewAddress where
  nowhere : ⊥ → Unit
  nowhere ()
  Reply = Pushout nowhere nowhere

  required : Reply → Bool
  required (inl _) = false
  required (inr _) = true
  required (push () i)

  module Ticket = Issuance Reply Bool (λ z t → t ≡ required z)
  module Former = Issuance Unit Bool (λ x t → t ≡ required (inl x))

  old-warrant : Former.Before
  old-warrant = false , (λ _ → refl)

  reply-local : Ticket.After
  reply-local z = required z , refl

  cannot-preissue : Ticket.Before → ⊥
  cannot-preissue (w , cert) = true≢false (sym (cert (inr tt)) ∙ cert (inl tt))

  cannot-uniformize : Ticket.Uniform reply-local → ⊥
  cannot-uniformize same = cannot-preissue (Ticket.issue reply-local same .fst)
