Theory presentedClockPartitionWire
Ancestors presentedClockPartitionWords interactionResidentParts list pair option

(* Word-list fields are length-prefixed. A relation is a pair of word
   lists; each edge carries the five fields checked by the typed decoder. *)
Definition pcp_get_def:
  pcp_get = let words = ird_list ird_word in
    ird_pair ird_word (ird_pair (ird_list words)
      (ird_pair (ird_list (ird_pair words words)) (ird_pair words (ird_list words))))
End

Definition pcp_put_def:
  pcp_put = let words = iwr_list iwr_word in
    iwr_pair iwr_word (iwr_pair (iwr_list words)
      (iwr_pair (iwr_list (iwr_pair words words)) (iwr_pair words (iwr_list words))))
End

val pair_exact = fn a => fn b => MATCH_MP ird_pair_exact (CONJ a b);
val list_exact = MATCH_MP ird_list_exact;
val words_exact = list_exact ird_word_exact;
val rows_exact = list_exact words_exact;

Theorem pcp_get_exact:
  ird_exact pcp_get pcp_put
Proof
  simp[pcp_get_def,pcp_put_def,LET_THM] >>
  ACCEPT_TAC (pair_exact ird_word_exact (pair_exact rows_exact
    (pair_exact (list_exact (pair_exact words_exact words_exact))
                (pair_exact words_exact rows_exact))))
QED

Definition pcp_packet_def:
  pcp_packet n tables rels reps rows = 1n :: pcp_put (n,tables,rels,reps,rows)
End

Definition pcp_wire_def:
  pcp_wire [] = [] /\
  pcp_wire (opn::ws) = if opn = 0n then (if NULL ws then [37;1] else [])
    else if opn = 1 then
      (case pcp_get ws of
        SOME ((n,tables,rels,reps,rows),[]) =>
          [if pcp_words_check n tables rels reps rows then 1 else 0]
      | _ => [])
    else []
End

Theorem pcp_wire_packet:
  pcp_wire (pcp_packet n tables rels reps rows) =
  [if pcp_words_check n tables rels reps rows then 1 else 0]
Proof
  `pcp_get (pcp_put (n,tables,rels,reps,rows)) = SOME ((n,tables,rels,reps,rows),[])`
    by simp[pcp_get_exact |> REWRITE_RULE [ird_exact_def]] >>
  simp[pcp_wire_def,pcp_packet_def]
QED

Theorem pcp_wire_accept:
  pcp_wire input = [1] <=>
  ?n tables rels reps rows. input = pcp_packet n tables rels reps rows /\
    pcp_words_check n tables rels reps rows
Proof
  reverse eq_tac >- (rw[] >> simp[pcp_wire_packet]) >>
  Cases_on `input` >> simp[pcp_wire_def,AllCaseEqs()] >>
  rw[] >> gvs[pcp_get_exact |> REWRITE_RULE [ird_exact_def],pcp_packet_def] >>
  metis_tac[]
QED
