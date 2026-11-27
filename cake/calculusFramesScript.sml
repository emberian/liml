Theory calculusFrames
Ancestors
  residentCalculus list option

(* Terms and types have separate stack tags. Each constructor consumes its
   arguments in postfix order, so a constructor can never consume a type in
   place of a term. Numeric operands range over all naturals. *)
Datatype:
  rc_frame = FTerm rc_term | FType rc_ty
End

Definition rc_unpack_def:
  rc_unpack ([]:num list) st = SOME st /\
  rc_unpack (opn::xs) st =
    if opn = 0 then
      (case xs of i::rest => rc_unpack rest (FTerm (RVar i)::st) | _ => NONE)
    else if opn = 1 then
      (case xs of n::rest => rc_unpack rest (FTerm (RLit n)::st) | _ => NONE)
    else if opn = 2 then
      (case st of FTerm b::FTerm a::s => rc_unpack xs (FTerm (RAdd a b)::s)
                | _ => NONE)
    else if opn = 3 then
      (case st of FTerm b::FTerm a::s => rc_unpack xs (FTerm (RLet a b)::s)
                | _ => NONE)
    else if opn = 4 then
      (case xs of r::q::p::rest => rc_unpack rest (FTerm (RKnown r q p)::st)
                | _ => NONE)
    else if opn = 5 then
      (case st of FTerm p::FTerm q::FTerm r::s =>
                    rc_unpack xs (FTerm (RSeal r q p)::s)
                | _ => NONE)
    else if opn = 6 then rc_unpack xs (FType RNat::st)
    else if opn = 7 then
      (case st of FTerm q::FTerm r::s => rc_unpack xs (FType (RGround r q)::s)
                | _ => NONE)
    else NONE
Termination
  WF_REL_TAC `measure (LENGTH o FST)` >> simp[]
End

Definition rc_pack_term_def:
  rc_pack_term (RVar i) = [0n;i] /\
  rc_pack_term (RLit n) = [1;n] /\
  rc_pack_term (RAdd a b) = rc_pack_term a ++ rc_pack_term b ++ [2] /\
  rc_pack_term (RLet a b) = rc_pack_term a ++ rc_pack_term b ++ [3] /\
  rc_pack_term (RKnown r q p) = [4;r;q;p] /\
  rc_pack_term (RSeal r q p) = rc_pack_term r ++ rc_pack_term q ++ rc_pack_term p ++ [5]
End

Definition rc_pack_type_def:
  rc_pack_type RNat = [6n] /\
  rc_pack_type (RGround r q) = rc_pack_term r ++ rc_pack_term q ++ [7]
End

(* Contexts in the calculus put the newest binder at the head. *)
Definition rc_pack_context_def:
  rc_pack_context [] = [] /\
  rc_pack_context (A::G) = rc_pack_context G ++ rc_pack_type A
End

Definition rc_context_of_def:
  rc_context_of [] = SOME [] /\
  rc_context_of (FTerm t::st) = NONE /\
  rc_context_of (FType A::st) = OPTION_MAP (CONS A) (rc_context_of st)
End

Theorem rc_context_of_types[simp]:
  !G. rc_context_of (MAP FType G) = SOME G
Proof
  Induct >> simp[rc_context_of_def]
QED

Theorem rc_unpack_term_prefix:
  !t rest st. rc_unpack (rc_pack_term t ++ rest) st =
              rc_unpack rest (FTerm t::st)
Proof
  Induct >> simp[rc_pack_term_def,GSYM APPEND_ASSOC, Excl "APPEND_ASSOC",rc_unpack_def]
QED

Theorem rc_unpack_type_prefix:
  !A rest st. rc_unpack (rc_pack_type A ++ rest) st =
              rc_unpack rest (FType A::st)
Proof
  Cases >> simp[rc_pack_type_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                rc_unpack_term_prefix,rc_unpack_def]
QED

Theorem rc_unpack_context_prefix:
  !G rest st. rc_unpack (rc_pack_context G ++ rest) st =
              rc_unpack rest (MAP FType G ++ st)
Proof
  Induct >> simp[rc_pack_context_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                 rc_unpack_type_prefix]
QED

Theorem rc_unpack_judgement:
  rc_unpack (rc_pack_context G ++ rc_pack_term t ++ rc_pack_type A) [] =
    SOME (FType A::FTerm t::MAP FType G)
Proof
  `rc_unpack (rc_pack_type A) (FTerm t::MAP FType G) =
    SOME (FType A::FTerm t::MAP FType G)` by
    metis_tac[rc_unpack_type_prefix,APPEND_NIL,rc_unpack_def] >>
  simp[GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",rc_unpack_context_prefix,rc_unpack_term_prefix]
QED

Theorem rc_judgement_injective:
  rc_pack_context G ++ rc_pack_term t ++ rc_pack_type A =
  rc_pack_context D ++ rc_pack_term s ++ rc_pack_type B <=>
  G = D /\ t = s /\ A = B
Proof
  eq_tac >> strip_tac >| [
    `SOME (FType A::FTerm t::MAP FType G) = SOME (FType B::FTerm s::MAP FType D)`
      by metis_tac[rc_unpack_judgement] >> gvs[] >>
      metis_tac[rc_context_of_types,optionTheory.SOME_11],
    simp[]
  ]
QED
