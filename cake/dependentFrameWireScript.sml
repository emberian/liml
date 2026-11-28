Theory dependentFrameWire
Ancestors dependentFrameWords requestGrowthCanonical requestGrowthWire
          calculusPacketCanonical calculusWire natFrames list option pair

Triviality fields_exact:
  take_fields n ws = SOME (xs,rest) <=> n = LENGTH xs /\ ws = xs ++ rest
Proof metis_tac[take_fields_sound,take_fields_append]
QED

(* This equation quantifies over arbitrary incoming bytes. In particular,
   a capsule cannot import an authority fact inside its stored program. *)
Theorem df_parse_frame_exact:
  df_parse_frame ws = SOME (nread,witness,m,sel,old,fresh,donors,seams,vs,start,pre,post,l,r,w,a,B) <=>
  m <= 2 /\ ws = df_frame nread witness m sel old fresh donors seams vs start pre post l r w a B
Proof
  reverse eq_tac
  >- (rw[df_frame_def] >> simp[df_parse_frame_def,take_fields_append]) >>
  Cases_on `ws` >> simp[df_parse_frame_def] >> Cases_on `t` >>
  simp[df_parse_frame_def,AllCaseEqs()] >> strip_tac >>
  gvs[fields_exact,rg_parse_exact,df_frame_def]
QED

Theorem df_frame_roundtrip[simp]:
  m <= 2 ==>
  df_parse_frame (df_frame nread witness m sel old fresh donors seams vs start pre post l r w a B) =
    SOME (nread,witness,m,sel,old,fresh,donors,seams,vs,start,pre,post,l,r,w,a,B)
Proof simp[df_parse_frame_exact]
QED

Theorem df_parse_capture_exact:
  df_parse_capture ws = SOME (nread,m,sel,old,fresh,donors,seams,fs,vs,s,pre,post,l,r,w,a,B) <=>
  m <= 2 /\ 0::ws = df_capture_packet nread m sel old fresh donors seams fs vs s pre post l r w a B
Proof
  Cases_on `ws` >> simp[df_parse_capture_def,AllCaseEqs(),rg_parse_exact,df_capture_packet_def] >> metis_tac[]
QED

Theorem df_parse_reopen_exact:
  df_parse_reopen ws = SOME (fs,nread,wit,m,sel,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) <=>
  m <= 2 /\ 1::ws = df_reopen_packet fs
      (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)
Proof
  Cases_on `ws` >> simp[df_parse_reopen_def,df_reopen_packet_def] >>
  simp[AllCaseEqs(),rc_read_facts_exact,df_parse_frame_exact] >> metis_tac[]
QED

Theorem df_parse_grow_exact:
  df_parse_grow ws = SOME (m,sel,more,rows,rim,fs,nread,wit,q,k,old,fresh,donors,seams,vs,s,pre,post,l,r,w,a,B) <=>
  m <= 2 /\ q <= 2 /\ 2::ws = df_grow_packet m sel more rows rim fs
      (df_frame nread wit q k old fresh donors seams vs s pre post l r w a B)
Proof
  reverse eq_tac >- (rw[df_grow_packet_def] >>
    simp[df_parse_grow_def,take_fields_append,take_pairs_pack,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC"]) >>
  Cases_on `ws` >> simp[df_parse_grow_def] >> Cases_on `t` >> simp[df_parse_grow_def] >>
  Cases_on `t'` >> simp[df_parse_grow_def] >> Cases_on `t` >> simp[df_parse_grow_def] >>
  Cases_on `t'` >> simp[df_parse_grow_def] >> Cases_on `t` >> simp[df_parse_grow_def,AllCaseEqs()] >>
  strip_tac >> gvs[fields_exact,rg_read_rows_exact,take_pairs_exact,rc_read_facts_exact,
                    df_parse_frame_exact,df_grow_packet_def,APPEND_ASSOC]
QED

Theorem df_wire_capture:
  m <= 2 ==>
  df_wire_with serve (df_capture_packet nread m sel old fresh donors seams fs vs s pre post l r w a B) =
    serve 0 nread [] m sel old fresh donors seams fs vs s pre post l r w a B
Proof simp[df_capture_packet_def,df_wire_with_def,df_parse_capture_def]
QED

Theorem df_wire_reopen:
  m <= 2 ==>
  df_wire_with serve (df_reopen_packet fs
    (df_frame nread wit m sel old fresh donors seams vs s pre post l r w a B)) =
    serve 1 nread wit m sel old fresh donors seams fs vs s pre post l r w a B
Proof simp[df_reopen_packet_def,df_wire_with_def,df_parse_reopen_def]
QED

Theorem df_wire_grow:
  m <= 2 /\ q <= 2 ==>
  df_wire_with serve (df_grow_packet m sel more rows rim fs
    (df_frame nread wit q k old fresh donors seams vs s pre post l r w a B)) =
    serve 1 nread wit m sel old (fresh ++ more) (donors ++ rows) (seams ++ rim) fs vs s pre post l r w a B
Proof
  simp[df_grow_packet_def,df_wire_with_def,df_parse_grow_def,GSYM APPEND_ASSOC,Excl "APPEND_ASSOC",
       take_fields_append,take_pairs_pack]
QED

(* The live checker cannot be supplied both an archived fact field and a
   current one. Even a correctly encoded growth request is inadmissible
   as a frame when it tries to carry authority from the capturing vat. *)
Theorem df_archived_facts_rejected:
  m <= 2 /\ fs <> [] ==>
  df_parse_frame (nread::LENGTH wit::(wit ++
    rg_packet m sel old fresh donors seams fs vs s pre post l r w a B)) = NONE
Proof Cases_on `fs` >> simp[df_parse_frame_def,take_fields_append]
QED

Theorem df_wire_malformed:
  df_wire_with serve [] = [2] /\
  (df_parse_capture ws = NONE ==> df_wire_with serve (0::ws) = [2]) /\
  (df_parse_reopen ws = NONE ==> df_wire_with serve (1::ws) = [2]) /\
  (df_parse_grow ws = NONE ==> df_wire_with serve (2::ws) = [2]) /\
  (2 < tag ==> df_wire_with serve (tag::ws) = [2])
Proof simp[df_wire_with_def]
QED
