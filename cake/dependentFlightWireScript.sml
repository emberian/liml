Theory dependentFlightWire
Ancestors dependentFlightWords dependentFrameWire dependentFrameWords
          requestGrowthWire calculusWire natFrames list option pair

Theorem df_flight_issue_packet:
  m <= 2 ==>
  df_flight_with serve (df_issue_packet fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)) =
  serve 2 nread wit m sel old fresh donors seams fs vs s pre post l r w a B
Proof
  simp[df_issue_packet_def,df_reopen_packet_def,df_flight_with_def,
       df_wire_with_def,df_parse_reopen_def]
QED

Theorem df_flight_issue_growth_packet:
  m <= 2 /\ q <= 2 ==>
  df_flight_with serve (df_issue_growth_packet m sel more rows rim fs
    (df_frame nread wit q k old fresh donors seams vs s pre post l r w a B)) =
  serve 2 nread wit m sel old (fresh ++ more) (donors ++ rows) (seams ++ rim)
    fs vs s pre post l r w a B
Proof
  simp[df_issue_growth_packet_def,df_grow_packet_def,df_flight_with_def,
       df_wire_with_def,df_parse_grow_def,take_fields_append,take_pairs_pack,
       GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]
QED

(* A captured, unissued reply slot must be zero at the return boundary;
   only the live caller supplies the answer passed to the continuation. *)
Theorem df_flight_return_frame:
  m <= 2 ==>
  df_flight_with serve (df_return_packet reply fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)) =
  (if a = 0 /\ LENGTH wit = nread + 6 then
     serve 3 nread wit m sel old fresh donors seams fs vs s pre post l r w reply B
   else [2])
Proof
  simp[df_return_packet_def,df_reopen_packet_def,df_flight_with_def,df_parse_reopen_def]
QED

Theorem df_flight_return_packet:
  m <= 2 /\ LENGTH wit = nread + 6 ==>
  df_flight_with serve (df_return_packet reply fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w 0 B)) =
  serve 3 nread wit m sel old fresh donors seams fs vs s pre post l r w reply B
Proof simp[df_flight_return_frame]
QED

(* Inverting an arbitrary return that got past the wire checks recovers
   the exact archived source and its issued evidence from the same bytes. *)
Theorem df_flight_return_exact:
  out <> [2] ==>
  (df_flight_with serve (2::reply::ws) = out <=>
   ?fs nread wit m sel old fresh donors seams vs s pre post l r w B.
     m <= 2 /\ LENGTH wit = nread + 6 /\
     2::reply::ws = df_return_packet reply fs
       (df_frame nread wit m sel old fresh donors seams vs s pre post l r w 0 B) /\
     serve 3 nread wit m sel old fresh donors seams fs vs s pre post l r w reply B = out)
Proof
  strip_tac >> reverse eq_tac
  >- (strip_tac >> asm_rewrite_tac[] >> simp[df_flight_return_packet]) >>
  Cases_on `df_parse_reopen ws` >- simp[df_flight_with_def] >>
  PairCases_on `x` >> simp[df_flight_with_def,AllCaseEqs()] >> strip_tac >>
  qpat_x_assum `df_parse_reopen ws = SOME _`
    (strip_assume_tac o MATCH_MP (iffLR df_parse_reopen_exact)) >>
  gvs[df_return_packet_def] >> metis_tac[listTheory.TL]
QED
