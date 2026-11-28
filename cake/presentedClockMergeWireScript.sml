Theory presentedClockMergeWire
Ancestors presentedClockMergeSummary presentedClockMergeReport interactionResidentParts list pair option

(* The two natural lists and the list of proof observations each carry a
   count. A proof observation occupies three words, in the order target,
   truth, dictionary index. *)
Definition pcm_get_def:
  pcm_get =
    let words = ird_list ird_word;
        row = ird_pair ird_word (ird_pair ird_word ird_word) in
    ird_pair ird_word (ird_pair ird_word (ird_pair words (ird_pair words (ird_list row))))
End

Definition pcm_put_def:
  pcm_put =
    let words = iwr_list iwr_word;
        row = iwr_pair iwr_word (iwr_pair iwr_word iwr_word) in
    iwr_pair iwr_word (iwr_pair iwr_word (iwr_pair words (iwr_pair words (iwr_list row))))
End

val pair_exact = fn a => fn b => MATCH_MP ird_pair_exact (CONJ a b);
val list_exact = MATCH_MP ird_list_exact;
val words_exact = list_exact ird_word_exact;
val row_exact = pair_exact ird_word_exact (pair_exact ird_word_exact ird_word_exact);

Theorem pcm_get_exact:
  ird_exact pcm_get pcm_put
Proof
  simp[pcm_get_def,pcm_put_def,LET_THM] >>
  ACCEPT_TAC (pair_exact ird_word_exact (pair_exact ird_word_exact
    (pair_exact words_exact (pair_exact words_exact (list_exact row_exact)))))
QED

Definition pcm_packet_def:
  pcm_packet mode d labels bits rows = 1n :: pcm_put (mode,d,labels,bits,rows)
End

Definition pcm_wire_def:
  pcm_wire [] = [] /\
  pcm_wire (opn::ws) =
    if opn = 0n then (if NULL ws then [38;1] else []) else
    if opn = 1 then
      (case pcm_get ws of
         SOME ((mode,d,labels,bits,rows),[]) => pcmv_service mode d labels bits rows
       | _ => [])
    else []
End

Theorem pcm_wire_packet:
  pcm_wire (pcm_packet mode d labels bits rows) = pcmv_service mode d labels bits rows
Proof
  `pcm_get (pcm_put (mode,d,labels,bits,rows)) = SOME ((mode,d,labels,bits,rows),[])`
    by simp[pcm_get_exact |> REWRITE_RULE [ird_exact_def]] >>
  simp[pcm_packet_def,pcm_wire_def]
QED

Theorem pcm_wire_result:
  out <> [] ==>
  (pcm_wire input = out <=>
   (input = [0] /\ out = [38;1]) \/
   ?mode d labels bits rows. input = pcm_packet mode d labels bits rows /\
                             pcmv_service mode d labels bits rows = out)
Proof
  strip_tac >> reverse eq_tac >- (rw[] >> simp[pcm_wire_def,pcm_wire_packet]) >>
  Cases_on `input` >> simp[pcm_wire_def,AllCaseEqs(),NULL_EQ] >>
  rw[] >> gvs[pcm_get_exact |> REWRITE_RULE [ird_exact_def],pcm_packet_def] >> metis_tac[]
QED

Theorem pcm_wire_success:
  pcm_wire input = 1::receipt <=>
  ?mode d labels bits rows. input = pcm_packet mode d labels bits rows /\
                            pcmv_service mode d labels bits rows = 1::receipt
Proof simp[pcm_wire_result]
QED

Theorem pcm_wire_malformed:
  pcm_wire input = [] <=>
  input <> [0] /\ ~?mode d labels bits rows. input = pcm_packet mode d labels bits rows
Proof
  `pcm_wire [0] = [38;1]` by simp[pcm_wire_def] >>
  Cases_on `pcm_wire input = []` >> simp[] >>
  metis_tac[pcm_wire_result,pcm_wire_packet,pcmv_service_nonempty,NOT_CONS_NIL]
QED

Theorem pcm_wire_report:
  pcm_wire input = pcmv_report records <=>
  ?mode d labels bits rows. input = pcm_packet mode d labels bits rows /\
    pcmv_valid mode d labels bits rows /\
    (mode <> 2 \/ pcmv_mixed bits labels = NONE) /\
    records = pcmv_records mode labels bits rows
Proof
  mp_tac (Q.INST [`receipt` |-> `LENGTH records::pcmv_put_records records`]
            pcm_wire_success) >>
  rewrite_tac[GSYM pcmv_report_def,pcmv_service_report]
QED

Theorem pcm_wire_framing_examples:
  pcm_wire [0] = [38;1] /\ pcm_wire [0;1] = [] /\ pcm_wire [2] = [] /\
  pcm_wire [1;0;1;0;0;1;0;1] = [] /\ pcm_wire [1;0;1;0;0;0;4] = [] /\
  pcm_packet 0 9 [3;4] [1] [(2,1,8);(3,0,5)] = [1;0;9;2;3;4;1;1;2;2;1;8;3;0;5]
Proof EVAL_TAC
QED

(* The same two receipts become a clash, are hidden, or expose a pair of
   differently observed members, depending on the selected class policy. *)
Theorem pcm_wire_mixed_class:
  let payload = [2;2;0;0;2;0;1;2;0;0;0;1;1;1] in
  pcm_wire (1::0::payload) = [1;1;0;1;2;1;3;2;0;0;0;1;1;1] /\
  pcm_wire (1::1::payload) = [1;1;0;1;2;0;0;0] /\
  pcm_wire (1::2::payload) = [2;0;1;0]
Proof EVAL_TAC
QED
