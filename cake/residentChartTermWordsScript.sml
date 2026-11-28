Theory residentChartTermWords
Ancestors
  dependentCoordinateProgram natFrames list option pair arithmetic

(* Postfix instruction operands are immediate natural words. A lookup
   counts its table pairs, so a table key or value can have any opcode's
   numeric value. Branches retain their source order. *)
Definition dc_pack_term_def:
  dc_pack_term DCPFail = [0n] /\
  dc_pack_term (DCPConst n) = [1;n] /\
  dc_pack_term (DCPField row col) = [2;row;col] /\
  dc_pack_term (DCPLookup table key) =
    dc_pack_term key ++ (3::LENGTH table::pack_pairs table) /\
  dc_pack_term (DCPIf l r yes no) =
    dc_pack_term l ++ dc_pack_term r ++ dc_pack_term yes ++ dc_pack_term no ++ [4] /\
  dc_pack_term (DCPThen first second) = dc_pack_term first ++ dc_pack_term second ++ [5] /\
  dc_pack_term (DCPOrElse first fallback) =
    dc_pack_term first ++ dc_pack_term fallback ++ [6] /\
  dc_pack_term DCPRows = [7] /\
  dc_pack_term (DCPWidth row) = [8;row]
End

Definition dc_emit_term_def:
  dc_emit_term DCPFail tail = 0n::tail /\
  dc_emit_term (DCPConst n) tail = 1::n::tail /\
  dc_emit_term (DCPField row col) tail = 2::row::col::tail /\
  dc_emit_term (DCPLookup table key) tail =
    dc_emit_term key (3::LENGTH table::(pack_pairs table ++ tail)) /\
  dc_emit_term (DCPIf l r yes no) tail =
    dc_emit_term l (dc_emit_term r (dc_emit_term yes (dc_emit_term no (4::tail)))) /\
  dc_emit_term (DCPThen first second) tail =
    dc_emit_term first (dc_emit_term second (5::tail)) /\
  dc_emit_term (DCPOrElse first fallback) tail =
    dc_emit_term first (dc_emit_term fallback (6::tail)) /\
  dc_emit_term DCPRows tail = 7::tail /\
  dc_emit_term (DCPWidth row) tail = 8::row::tail
End

Theorem dc_emit_suffix:
  !prog tail. dc_emit_term prog tail = dc_pack_term prog ++ tail
Proof Induct >> simp[dc_emit_term_def,dc_pack_term_def]
QED

Theorem dc_pack_fast:
  dc_pack_term prog = dc_emit_term prog []
Proof simp[dc_emit_suffix]
QED

Definition dc_step_def:
  dc_step opn (xs:num list) st =
    if opn = 0n then SOME (xs,DCPFail::st)
    else if opn = 1 then
      (case xs of n::rest => SOME (rest,DCPConst n::st) | _ => NONE)
    else if opn = 2 then
      (case xs of i::j::rest => SOME (rest,DCPField i j::st) | _ => NONE)
    else if opn = 3 then
      (case (xs,st) of
         (n::more,key::s) =>
           (case take_pairs n more of
              SOME (table,rest) => SOME (rest,DCPLookup table key::s) | NONE => NONE)
       | _ => NONE)
    else if opn = 4 then
      (case st of no::yes::r::l::s => SOME (xs,DCPIf l r yes no::s) | _ => NONE)
    else if opn = 5 then
      (case st of b::a::s => SOME (xs,DCPThen a b::s) | _ => NONE)
    else if opn = 6 then
      (case st of b::a::s => SOME (xs,DCPOrElse a b::s) | _ => NONE)
    else if opn = 7 then SOME (xs,DCPRows::st)
    else if opn = 8 then
      (case xs of i::rest => SOME (rest,DCPWidth i::st) | _ => NONE)
    else NONE
End

Triviality dc_step_length:
  dc_step opn xs st = SOME (rest,s) ==> LENGTH rest <= LENGTH xs
Proof
  rw[dc_step_def] >> BasicProvers.every_case_tac >> gvs[] >>
  imp_res_tac take_pairs_sound >> gvs[]
QED

(* Every instruction consumes at least the opcode. Parsing a lookup
   consumes its pair words once. The input frame bounds the entire scan. *)
Definition dc_unpack_def:
  dc_unpack ([]:num list) st = SOME st /\
  dc_unpack (opn::xs) st =
    case dc_step opn xs st of
      NONE => NONE
    | SOME (rest,s) => dc_unpack rest s
Termination
  WF_REL_TAC `measure (LENGTH o FST)` >> simp[] >>
  metis_tac[dc_step_length,LESS_EQ_IMP_LESS_SUC]
End

Definition dc_parse_term_def:
  dc_parse_term tape =
    case dc_unpack tape [] of SOME [prog] => SOME prog | _ => NONE
End

Theorem dc_unpack_prefix:
  !prog tail st.
    dc_unpack (dc_pack_term prog ++ tail) st = dc_unpack tail (prog::st)
Proof
  Induct >> simp[dc_pack_term_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                 dc_unpack_def,dc_step_def,take_pairs_pack]
QED

(* Stack conservation accounts for the source words of every completed
   subtree, including every operand consumed by the current instruction. *)
Definition dc_stack_def:
  dc_stack [] = [] /\
  dc_stack (p::st) = dc_stack st ++ dc_pack_term p
End

Theorem dc_step_conserves:
  dc_step opn xs st = SOME (rest,s) ==>
  dc_stack s ++ rest = dc_stack st ++ (opn::xs)
Proof
  simp[dc_step_def] >> rw[] >>
  gvs[AllCaseEqs(),take_pairs_exact,dc_stack_def,dc_pack_term_def,
      GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Theorem dc_unpack_sound:
  !ws st final. dc_unpack ws st = SOME final ==> dc_stack final = dc_stack st ++ ws
Proof
  recInduct dc_unpack_ind >> conj_tac >- simp[Once dc_unpack_def] >>
  rpt gen_tac >> strip_tac >> simp[Once dc_unpack_def,AllCaseEqs()] >>
  rpt strip_tac >> gvs[] >>
  `dc_stack final = dc_stack s ++ rest` by metis_tac[] >>
  drule dc_step_conserves >> simp[]
QED

Theorem dc_parse_term_exact:
  dc_parse_term ws = SOME p <=> ws = dc_pack_term p
Proof
  eq_tac
  >- (simp[dc_parse_term_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
      drule dc_unpack_sound >> simp[dc_stack_def]) >>
  strip_tac >> gvs[dc_parse_term_def] >>
  `dc_unpack (dc_pack_term p) [] = SOME [p]` by
    metis_tac[dc_unpack_prefix,APPEND_NIL,dc_unpack_def] >>
  simp[]
QED
