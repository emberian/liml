Theory strategyWire
Ancestors
  uniformStrategy natFrames list option pair arithmetic

(* Postfix trees have exact stack boundaries. A guard consumes its two
   immediate numeric operands as data, so observation and action IDs
   may have any value, including the operation tags themselves. *)
Definition us_unpack_def:
  us_unpack ([]:num list) st = SOME st /\
  us_unpack (opn::ws) st =
    if opn = 0 then us_unpack ws (USStop F::st)
    else if opn = 1 then us_unpack ws (USStop T::st)
    else if opn = 2 then
      (case (ws,st) of (k::a::tail,t::s) => us_unpack tail (USGuard k a t::s)
                     | _ => NONE)
    else if opn = 3 then
      (case st of u::t::s => us_unpack ws (USAny t u::s) | _ => NONE)
    else if opn = 4 then
      (case st of u::t::s => us_unpack ws (USAll t u::s) | _ => NONE)
    else NONE
Termination
  WF_REL_TAC `measure (LENGTH o FST)` >> simp[]
End

Definition us_pack_def:
  us_pack (USStop b) = [if b then 1n else 0] /\
  us_pack (USGuard k a t) = us_pack t ++ [2;k;a] /\
  us_pack (USAny t u) = us_pack t ++ us_pack u ++ [3] /\
  us_pack (USAll t u) = us_pack t ++ us_pack u ++ [4]
End

Definition us_parse_def:
  us_parse ws = case us_unpack ws [] of SOME [t] => SOME t | _ => NONE
End

Definition us_result_def:
  us_result NONE = [0n] /\
  us_result (SOME row) = 1::pack_pairs row
End

Definition us_wire_with_def:
  us_wire_with solve ws = case us_parse ws of NONE => [2n] | SOME t => us_result (solve t)
End

Theorem us_unpack_prefix:
  !t ws st. us_unpack (us_pack t ++ ws) st = us_unpack ws (t::st)
Proof
  Induct >> simp[us_pack_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",us_unpack_def] >>
  Cases >> simp[us_unpack_def]
QED

Definition us_pack_stack_def:
  us_pack_stack [] = [] /\
  us_pack_stack (t::st) = us_pack_stack st ++ us_pack t
End

Theorem us_step_conserves:
  us_unpack (opn::ws) st = SOME last ==>
    ?rest s. us_unpack rest s = SOME last /\ LENGTH rest <= LENGTH ws /\
             us_pack_stack s ++ rest = us_pack_stack st ++ (opn::ws)
Proof
  simp[Once us_unpack_def] >> rw[] >> gvs[AllCaseEqs()] >>
  first_assum (fn th => let val (f,s)=dest_comb(lhs(concl th))
                            val (_,ws)=dest_comb f
                        in exists_tac ws >> exists_tac s end) >>
  simp[us_pack_stack_def,us_pack_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

Theorem us_unpack_conserves:
  !ws st last. us_unpack ws st = SOME last ==>
    us_pack_stack last = us_pack_stack st ++ ws
Proof
  gen_tac >> completeInduct_on `LENGTH ws` >> Cases_on `ws` >- simp[us_unpack_def] >>
  rpt strip_tac >> imp_res_tac us_step_conserves >>
  metis_tac[arithmeticTheory.LESS_EQ_IMP_LESS_SUC,LENGTH]
QED

Theorem us_parse_exact:
  us_parse ws = SOME t <=> ws = us_pack t
Proof
  reverse eq_tac >- (rw[] >>
    `us_unpack (us_pack t) [] = SOME [t]` by metis_tac[us_unpack_prefix,us_unpack_def,APPEND_NIL] >>
    simp[us_parse_def]) >>
  simp[us_parse_def,AllCaseEqs()] >> strip_tac >>
  drule us_unpack_conserves >> simp[us_pack_stack_def]
QED

Theorem us_plan_packet[simp]:
  us_wire_with solve (us_pack t) = us_result (solve t)
Proof
  `us_parse (us_pack t) = SOME t` by simp[us_parse_exact] >>
  simp[us_wire_with_def]
QED

Theorem us_wire_parse_failure:
  (us_wire_with solve ws = [2]) <=> !t. ws <> us_pack t
Proof
  Cases_on `us_parse ws` >> simp[us_wire_with_def] >>
  gvs[GSYM us_parse_exact] >> Cases_on `solve x` >> simp[us_result_def]
QED

Theorem us_packed_rows_inj:
  !xs ys. (pack_pairs xs = pack_pairs ys) <=> (xs = ys)
Proof
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp[pack_pairs_def] >>
  rpt (PairCases_on `h` ORELSE PairCases_on `h'`) >>
  simp[pack_pairs_def,CONJ_ASSOC]
QED

Theorem us_result_injective:
  (us_result x = us_result y) <=> (x = y)
Proof
  Cases_on `x` >> Cases_on `y` >> simp[us_result_def,us_packed_rows_inj]
QED

(* The complete non-malformed response identifies a single encoded input
   tree and the exact returned assignment, including an empty assignment. *)
Theorem us_wire_result_exact:
  (us_wire_with solve ws = us_result out) <=>
    ?t. ws = us_pack t /\ solve t = out
Proof
  Cases_on `us_parse ws`
  >- (Cases_on `out` >> simp[us_wire_with_def,us_result_def,GSYM us_parse_exact]) >>
  simp[us_wire_with_def,us_result_injective,GSYM us_parse_exact]
QED

(* A retained policy is a finite partial function. Repeated keys,
   including repeated equal decisions, have no canonical row frame. *)
Definition us_extension_parse_def:
  us_extension_parse [] = NONE /\
  us_extension_parse (n::ws) =
    case take_pairs n ws of
      NONE => NONE
    | SOME (row,rest) =>
        if us_consistent row then
          (case us_parse rest of NONE => NONE | SOME t => SOME (row,t))
        else NONE
End

Definition us_extension_packet_def:
  us_extension_packet row t = LENGTH row :: (pack_pairs row ++ us_pack t)
End

Definition us_extend_wire_with_def:
  us_extend_wire_with extend ws =
    case us_extension_parse ws of
      NONE => [2n]
    | SOME (row,t) => us_result (extend row t)
End

Theorem us_extension_parse_exact:
  us_extension_parse ws = SOME (row,t) <=>
  us_consistent row /\ ws = us_extension_packet row t
Proof
  reverse eq_tac
  >- (rw[us_extension_packet_def] >>
      `us_parse (us_pack t) = SOME t` by simp[us_parse_exact] >>
      simp[us_extension_parse_def,take_pairs_pack]) >>
  Cases_on `ws` >> simp[us_extension_parse_def,AllCaseEqs()] >>
  strip_tac >> gvs[take_pairs_exact,us_parse_exact,us_extension_packet_def]
QED

Theorem us_extend_packet:
  us_extend_wire_with extend (us_extension_packet row t) =
    if us_consistent row then us_result (extend row t) else [2]
Proof
  `us_parse (us_pack t) = SOME t` by simp[us_parse_exact] >>
  simp[us_extend_wire_with_def,us_extension_packet_def,us_extension_parse_def,take_pairs_pack] >>
  BasicProvers.every_case_tac >> gvs[]
QED

Theorem us_extend_wire_result_exact:
  (us_extend_wire_with extend ws = us_result out) <=>
    ?row t. us_consistent row /\ ws = us_extension_packet row t /\ extend row t = out
Proof
  Cases_on `us_extension_parse ws`
  >- (Cases_on `out` >> simp[us_extend_wire_with_def,us_result_def] >>
      metis_tac[us_extension_parse_exact,NOT_SOME_NONE]) >>
  PairCases_on `x` >> simp[us_extend_wire_with_def,us_result_injective] >>
  metis_tac[us_extension_parse_exact,SOME_11,PAIR_EQ]
QED

Theorem us_extend_wire_parse_failure:
  (us_extend_wire_with extend ws = [2]) <=>
    !row t. us_consistent row ==> ws <> us_extension_packet row t
Proof
  Cases_on `us_extension_parse ws` >-
    (simp[us_extend_wire_with_def] >> metis_tac[us_extension_parse_exact,NOT_SOME_NONE]) >>
  PairCases_on `x` >> Cases_on `extend x0 x1` >>
  simp[us_extend_wire_with_def,us_result_def] >> metis_tac[us_extension_parse_exact]
QED
