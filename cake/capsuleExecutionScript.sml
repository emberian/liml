Theory capsuleExecution
Ancestors
  requestMoveExecution vatTranslation vatWire capsuleResult capsuleWire openImage

Theorem oi_wire_packet:
  oi_wire (oi_packet old new entry tape facts grants fuel) =
    oi_result (oi_run old new entry tape facts grants fuel)
Proof simp[oi_wire_def]
QED

Theorem oi_wire_bad:
  oi_wire ws = [2] <=> oi_parse ws = NONE \/
    ?old new entry tape facts grants fuel.
      ws = oi_packet old new entry tape facts grants fuel /\
      FST (oi_run old new entry tape facts grants fuel) = OIBad
Proof
  Cases_on `oi_parse ws` >> simp[oi_wire_def,GSYM oi_parse_exact] >>
  PairCases_on `x` >> simp[oi_result_bad] >> metis_tac[]
QED

(* Both the original and edited image travel as ordinary values. A client
   may restart the worker and supply this packet without any saved heap. *)
Theorem translated_capsule_exact:
  AppReturns (LIST_TYPE NUM (27::oi_packet old new entry tape facts grants fuel))
    vat_wire_v (LIST_TYPE NUM words) <=>
  oi_result (oi_run old new entry tape facts grants fuel) = words
Proof
  simp[worker_returns_exact,vat_wire_def,oi_wire_packet]
QED

Theorem translated_capsule:
  AppReturns (LIST_TYPE NUM (27::oi_packet old new entry tape facts grants fuel))
    vat_wire_v (LIST_TYPE NUM (oi_result (oi_run old new entry tape facts grants fuel)))
Proof simp[translated_capsule_exact]
QED

(* Also covers arbitrary bytecode supplied by another vat. The sole [2]
   verdict covers invalid framing, ill-formed code or an ambiguous fact cut. *)
Theorem translated_capsule_bad:
  AppReturns (LIST_TYPE NUM (27::ws)) vat_wire_v (LIST_TYPE NUM [2]) <=>
    oi_parse ws = NONE \/ ?old new entry tape facts grants fuel.
      ws = oi_packet old new entry tape facts grants fuel /\
      FST (oi_run old new entry tape facts grants fuel) = OIBad
Proof simp[worker_returns_exact,vat_wire_def,oi_wire_bad]
QED
