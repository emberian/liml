Theory calculusWire
Ancestors
  residentChecker calculusFrames list pair option

(* The owner supplies its pinned ground facts.  Terms cannot extend this
   prefix or reinterpret a failed check as an admission.  The postfix
   decoder distinguishes terms and types even in an ill-typed packet. *)
Definition rc_read_facts_def:
  rc_read_facts 0 (xs:num list) = SOME ([],xs) /\
  rc_read_facts (SUC n) (r::q::p::xs) =
    (case rc_read_facts n xs of
       NONE => NONE
     | SOME (fs,rest) => SOME ((r,q,p)::fs,rest)) /\
  rc_read_facts (SUC _) _ = NONE
End

Definition rc_write_facts_def:
  rc_write_facts ([]:(num # num # num) list) = [] /\
  rc_write_facts ((r,q,p)::fs) = r::q::p::rc_write_facts fs
End

Theorem rc_read_write_facts[simp]:
  !fs rest. rc_read_facts (LENGTH fs) (rc_write_facts fs ++ rest) = SOME (fs,rest)
Proof
  Induct >> simp[rc_write_facts_def,rc_read_facts_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp[rc_write_facts_def,rc_read_facts_def]
QED

Definition rc_read_types_def:
  rc_read_types 0 st = SOME ([],st) /\
  rc_read_types (SUC n) (FType A::st) =
    (case rc_read_types n st of
       NONE => NONE
     | SOME (As,rest) => SOME (A::As,rest)) /\
  rc_read_types (SUC _) _ = NONE
End

Definition rc_read_terms_def:
  rc_read_terms 0 st = SOME ([],st) /\
  rc_read_terms (SUC n) (FTerm t::st) =
    (case rc_read_terms n st of
       NONE => NONE
     | SOME (ts,rest) => SOME (t::ts,rest)) /\
  rc_read_terms (SUC _) _ = NONE
End

Theorem rc_read_types_map[simp]:
  !G rest. rc_read_types (LENGTH G) (MAP FType G ++ rest) = SOME (G,rest)
Proof
  Induct >> simp[rc_read_types_def]
QED

Theorem rc_read_terms_map[simp]:
  !ts rest. rc_read_terms (LENGTH ts) (MAP FTerm ts ++ rest) = SOME (ts,rest)
Proof
  Induct >> simp[rc_read_terms_def]
QED

Definition rc_answer_def:
  rc_answer verdict = if verdict then [1n] else [0]
End

Definition rc_check_wire_with_def:
  rc_check_wire_with decide (count::ws) =
    (case rc_read_facts count ws of NONE => [2] | SOME (fs,tape) =>
       case rc_unpack tape [] of
         SOME (FType A::FTerm t::st) =>
           (case rc_context_of st of NONE => [2] | SOME G => rc_answer (decide fs G t A))
       | _ => [2]) /\
  rc_check_wire_with decide [] = [2]
End

Definition rc_check_wire_def:
  rc_check_wire ws = rc_check_wire_with rc_decide ws
End

Definition rc_inst_wire_with_def:
  rc_inst_wire_with run (count::n::s::ws) =
    (case rc_read_facts count ws of NONE => [2] | SOME (fs,tape) =>
       case rc_unpack tape [] of
         SOME (FType B::FType A::FTerm t::st) =>
           (case rc_read_types s st of NONE => [2] | SOME (G,rest) =>
              case rc_read_terms n rest of NONE => [2] | SOME (args,base) =>
                (case rc_context_of base of NONE => [2] | SOME D =>
                   run fs D G args t A B))
       | _ => [2]) /\
  rc_inst_wire_with run _ = [2]
End

Definition rc_inst_answer_def:
  rc_inst_answer fs D G args t A B = rc_answer (rc_inst_check fs D G args t A B)
End

Definition rc_inst_wire_def:
  rc_inst_wire ws = rc_inst_wire_with rc_inst_answer ws
End

Definition rc_check_packet_def:
  rc_check_packet fs G t A = LENGTH fs :: (rc_write_facts fs ++
    (rc_pack_context G ++ rc_pack_term t ++ rc_pack_type A))
End

Theorem rc_check_packet_with:
  rc_check_wire_with decide (rc_check_packet fs G t A) = rc_answer (decide fs G t A)
Proof
  simp[rc_check_packet_def,rc_check_wire_with_def,Excl "APPEND_ASSOC",rc_unpack_judgement]
QED

Theorem rc_check_packet_correct =
  REWRITE_RULE [GSYM rc_check_wire_def] (Q.INST [`decide` |-> `rc_decide`] rc_check_packet_with);

Definition rc_pack_args_def:
  rc_pack_args [] = [] /\
  rc_pack_args (a::rest) = rc_pack_args rest ++ rc_pack_term a
End

Theorem rc_unpack_args_prefix:
  !args rest st. rc_unpack (rc_pack_args args ++ rest) st =
                 rc_unpack rest (MAP FTerm args ++ st)
Proof
  Induct >> simp[rc_pack_args_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
                  rc_unpack_term_prefix]
QED

Definition rc_inst_packet_def:
  rc_inst_packet fs D G args t A B =
    LENGTH fs :: LENGTH args :: LENGTH G ::
      (rc_write_facts fs ++
       (rc_pack_context D ++ rc_pack_args args ++ rc_pack_context G ++
        rc_pack_term t ++ rc_pack_type A ++ rc_pack_type B))
End

Theorem rc_inst_packet_with:
  rc_inst_wire_with run (rc_inst_packet fs D G args t A B) = run fs D G args t A B
Proof
  `!st. rc_unpack (rc_pack_type B) st = SOME (FType B::st)`
      by metis_tac[rc_unpack_type_prefix,APPEND_NIL,rc_unpack_def] >>
  simp[rc_inst_packet_def,rc_inst_wire_with_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       rc_unpack_context_prefix,rc_unpack_args_prefix,rc_unpack_term_prefix,
       rc_unpack_type_prefix]
QED

Theorem rc_inst_packet_correct:
  rc_inst_wire (rc_inst_packet fs D G args t A B) =
    rc_answer (rc_inst_check fs D G args t A B)
Proof
  simp[rc_inst_wire_def,rc_inst_answer_def,rc_inst_packet_with]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "calculusWire");
