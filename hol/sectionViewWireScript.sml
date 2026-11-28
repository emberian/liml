Theory sectionViewWire
Ancestors sectionDisclosure interactionResidentParts list option pair arithmetic

(* Only the public projection is on the wire. A local handle of zero is
   represented by [1;0]; [0;0] encodes the absence of a handle. *)
Definition svw_get_handle_def:
  svw_get_handle ((flag:num)::n::xs) =
    (if flag = 1 then SOME (SOME n,xs)
     else if flag = 0 /\ n = 0 then SOME (NONE,xs) else NONE) /\
  svw_get_handle _ = NONE
End
Definition svw_put_handle_def:
  svw_put_handle NONE = [0n;0] /\ svw_put_handle (SOME n) = [1;n]
End

Theorem svw_handle_exact:
  ird_exact svw_get_handle svw_put_handle
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >> simp[svw_put_handle_def] >>
  Cases_on `xs` >> simp[svw_get_handle_def] >> Cases_on `t` >>
  rw[svw_get_handle_def] >> gvs[]
QED

Definition svw_get_row_def:
  svw_get_row xs =
    case ird_pair ird_word
            (ird_pair svw_get_handle (ird_list (ird_pair ird_word ird_word))) xs of
      NONE => NONE
    | SOME ((code,origin,steps),tail) => SOME (SDRow code origin steps,tail)
End
Definition svw_put_row_def:
  svw_put_row (SDRow code origin steps) =
    iwr_pair iwr_word (iwr_pair svw_put_handle (iwr_list (iwr_pair iwr_word iwr_word)))
             (code,origin,steps)
End
Definition svw_get_rows_def:
  svw_get_rows xs = ird_list (ird_pair ird_word svw_get_row) xs
End
Definition svw_put_rows_def:
  svw_put_rows rows = iwr_list (iwr_pair iwr_word svw_put_row) rows
End

val pairExact = fn a => fn b => MATCH_MP ird_pair_exact (CONJ a b);
val rowParts = pairExact ird_word_exact (pairExact svw_handle_exact
  (MATCH_MP ird_list_exact (pairExact ird_word_exact ird_word_exact)));

Theorem svw_row_exact:
  ird_exact svw_get_row svw_put_row
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >>
  simp[svw_get_row_def,svw_put_row_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE [ird_exact_def] rowParts]
QED

Theorem svw_rows_exact:
  ird_exact svw_get_rows svw_put_rows
Proof
  simp[svw_get_rows_def,svw_put_rows_def,ird_exact_def,
       REWRITE_RULE [ird_exact_def] (MATCH_MP ird_list_exact (pairExact ird_word_exact svw_row_exact))]
QED

Definition svw_wf_def:
  svw_wf rows <=>
    ALL_DISTINCT (MAP FST rows) /\
    EVERY (λr. sd_value (SND r) < 5 /\ ALL_DISTINCT (MAP FST (sd_paths (SND r)))) rows
End
Definition svw_get_query_def:
  svw_get_query [opn;a;b] =
    (if opn = 4 then SOME (SDStep a b) else if b <> 0 then NONE
     else if opn = 0 then SOME (SDSlot a)
     else if opn = 1 then SOME (SDMember a)
     else if opn = 2 then SOME (SDReading a)
     else if opn = 3 then SOME (SDOrigin a) else NONE) /\
  svw_get_query _ = NONE
End
Definition svw_put_query_def:
  svw_put_query (SDSlot a) = [0n;a;0] /\ svw_put_query (SDMember a) = [1;a;0] /\
  svw_put_query (SDReading a) = [2;a;0] /\ svw_put_query (SDOrigin a) = [3;a;0] /\
  svw_put_query (SDStep a b) = [4;a;b]
End

Theorem svw_query_exact:
  svw_get_query xs = SOME q <=> xs = svw_put_query q
Proof
  Cases_on `q` >> simp[svw_put_query_def] >>
  Cases_on `xs` >> simp[svw_get_query_def] >>
  Cases_on `t` >> simp[svw_get_query_def] >>
  Cases_on `t'` >> simp[svw_get_query_def] >>
  Cases_on `t` >> simp[svw_get_query_def] >> rw[] >> gvs[]
QED

Definition svw_decode_def:
  svw_decode (1::xs) =
    (case svw_get_rows xs of NONE => NONE | SOME (rows,tail) =>
       if svw_wf rows then OPTION_MAP (λq. (rows,q)) (svw_get_query tail) else NONE) /\
  svw_decode _ = NONE
End
Definition svw_packet_def:
  svw_packet rows q = 1n::(svw_put_rows rows ++ svw_put_query q)
End
Definition svw_answer_def:
  svw_answer (SDNat n) = [1n;n] /\
  svw_answer (SDBool b) = [1;if b then 1 else 0] /\
  svw_answer (SDLocal present n) = [1;if present then 1 else 0;n]
End
Definition svw_service_def:
  svw_service xs =
    if xs = [0n] then [39;1] else
    case svw_decode xs of NONE => [0] | SOME (rows,q) => svw_answer (sd_read rows q)
End

Theorem svw_decode_exact:
  svw_decode xs = SOME (rows,q) <=> svw_wf rows /\ xs = svw_packet rows q
Proof
  Cases_on `xs` >> simp[svw_decode_def,svw_packet_def] >>
  Cases_on `h = 1` >> gvs[svw_decode_def,svw_packet_def,AllCaseEqs(),EXISTS_PROD,
                           OPTION_MAP_EQ_SOME,svw_query_exact,
                           REWRITE_RULE [ird_exact_def] svw_rows_exact] >> metis_tac[]
QED

Theorem svw_execute:
  svw_wf rows ==> svw_service (svw_packet rows q) = svw_answer (sd_read rows q)
Proof
  strip_tac >> `svw_decode (svw_packet rows q) = SOME (rows,q)` by simp[svw_decode_exact] >>
  simp[svw_service_def,svw_packet_def]
QED

Theorem svw_handshake:
  svw_service [0] = [39;1]
Proof simp[svw_service_def]
QED

Theorem svw_query_response_exact:
  svw_service xs = 1::payload <=>
    ?rows q. svw_wf rows /\ xs = svw_packet rows q /\
             svw_answer (sd_read rows q) = 1::payload
Proof
  Cases_on `xs = [0]` >> gvs[svw_handshake,svw_packet_def] >>
  simp[svw_service_def,AllCaseEqs(),EXISTS_PROD,svw_decode_exact,svw_packet_def] >> metis_tac[]
QED

Theorem svw_refusal_exact:
  svw_service xs = [0] <=>
  xs <> [0] /\ ~?rows q. svw_wf rows /\ xs = svw_packet rows q
Proof
  pure_rewrite_tac[GSYM svw_decode_exact] >>
  Cases_on `xs = [0]` >> simp[svw_handshake,svw_service_def] >>
  `!v. svw_answer v <> [0]` by (Cases >> simp[svw_answer_def]) >>
  Cases_on `svw_decode xs` >> simp[] >> PairCases_on `x` >> simp[]
QED

(* Boolean and natural replies share a wire shape. At each fixed method the
   response distinguishes exactly the observations of the source interface. *)
Triviality svw_local_injective:
  svw_answer (sd_local x) = svw_answer (sd_local y) <=> x = y
Proof Cases_on `x` >> Cases_on `y` >> simp[sd_local_def,svw_answer_def]
QED

Theorem svw_answer_faithful:
  svw_answer (sd_read left q) = svw_answer (sd_read right q) <=>
  sd_read left q = sd_read right q
Proof
  Cases_on `q` >> simp[sd_read_def,svw_answer_def,svw_local_injective] >>
  rpt CASE_TAC >> gvs[]
QED

Theorem svw_observations_exact:
  svw_wf left /\ svw_wf right ==>
  ((!q. svw_service (svw_packet left q) = svw_service (svw_packet right q)) <=>
   sd_equal left right)
Proof simp[svw_execute,svw_answer_faithful,sd_public_equal]
QED
