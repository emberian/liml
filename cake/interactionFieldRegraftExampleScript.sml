Theory interactionFieldRegraftExample
Ancestors framedFutureExample fieldRegraftExecution replyProtocolExecution fieldRegraftWords
  fieldRegraftFlight fieldRegraftService replyProtocolService dependentCoordinateProgram
  dependentFrame dependentFrameWarrant dependentFrameWire dependentFrameWords dependentFrameService
  requestTransport residentCalculus vatTranslation list pred_set

(* The two permits name the same converted key, source port, warrant and
   pulled reply. Reordering the two clock ticks changes the receiving clock. *)
Definition ifrx_flight_def:
  ifrx_flight later = if later then ffx_flight 3 [F;T] else ffx_flight 2 [T;F]
End

Definition ifrx_clock_def:
  ifrx_clock later = if later then 6n else 5n
End

(* After the retained first field, this input is indexed by the receiving
   run's clock and the retained value. The output has that same ground type. *)
Definition ifrx_address_def:
  ifrx_address n = RGround (RVar (n+4)) (RVar n)
End

Definition ifrx_schema_def:
  ifrx_schema ground = if ground then
    RPRead RNat (RPRead (ifrx_address 0) (RPReturn (ifrx_address 1) (RVar 0)))
    else ffx_schema
End

Definition ifrx_archive_def:
  ifrx_archive later ground y = rp_archive 203 [y] (ifrx_schema ground) (ifrx_flight later)
End

Definition ifrx_open_def:
  ifrx_open later ground y = 8 :: (ffx_receipt (ifrx_clock later) ++
    (if ground then [1;ifrx_clock later;y] else [0]) ++ ifrx_archive later ground y)
End

Definition ifrx_regraft_def:
  ifrx_regraft old fresh ground y =
    frg_packet ffx_cut ffx_cut (DCPField 0 0)
      203 [y] (ifrx_schema ground) (ifrx_flight old) 203 (ifrx_schema ground) (ifrx_flight fresh)
End

Theorem ifrx_anchored:
  ?G H vs ws need more.
    frg_flight (ifrx_flight F) 203 = SOME (G,vs,[13;0;100;202],ffx_receipt 5,need) /\
    frg_flight (ifrx_flight T) 203 = SOME (H,ws,[13;0;100;202],ffx_receipt 6,more) /\
    set need SUBSET set ffx_cut /\ set more SUBSET set ffx_cut
Proof EVAL_TAC >> simp[]
QED

Triviality ifrx_issued:
  frg_issued (ifrx_flight b)
Proof Cases_on `b` >> EVAL_TAC
QED

Theorem ifrx_move:
  AppReturns (LIST_TYPE NUM (36 :: ifrx_regraft old fresh ground y)) vat_wire_v
    (LIST_TYPE NUM (frg_success [y] (ifrx_open fresh ground y)))
Proof
  simp[ifrx_regraft_def,ifrx_issued,translated_frg_packet] >>
  Cases_on `old` >> Cases_on `fresh` >> Cases_on `ground` >> EVAL_TAC
QED

(* Factor the independent return flight out of the arbitrary gift. The
   selected control and its lexical environment are then available directly. *)
Definition ifrx_context_def:
  ifrx_context = RNat :: rq_context (RAdd (RVar 0) (RLit 1)) [12]
End

Definition ifrx_environment_def:
  ifrx_environment b = [0;202;100;ifrx_clock b;0;12]
End

Triviality ifrx_certified:
  !b. ?need. frg_flight (ifrx_flight b) 203 =
    SOME (ifrx_context,ifrx_environment b,[13;0;100;202],ffx_receipt (ifrx_clock b),need) /\
    set need SUBSET set ffx_cut
Proof Cases >> EVAL_TAC >> simp[]
QED

Triviality ifrx_continue:
  rp_wire (rp_packet (gift ++ ffx_cut) xs (ifrx_archive b ground y)) =
    rp_present ifrx_context (ifrx_environment b) (gift ++ ffx_cut) 203 ([y] ++ xs)
      (ifrx_schema ground) (ifrx_flight b) (ffx_receipt (ifrx_clock b))
Proof
  pure_rewrite_tac[ifrx_archive_def,rp_packet_decodes] >>
  mp_tac (Q.SPEC `b` ifrx_certified) >> strip_tac >>
  `set need SUBSET set (gift ++ ffx_cut)` by (fs[SUBSET_DEF,MEM_APPEND] >> metis_tac[]) >>
  metis_tac[frg_resume_funded]
QED

Theorem ifrx_reopen:
  AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ ffx_cut) [] (ifrx_archive b ground y))) vat_wire_v
    (LIST_TYPE NUM (ifrx_open b ground y))
Proof
  pure_rewrite_tac[translated_reply_words,ifrx_continue] >>
  Cases_on `b` >> Cases_on `ground` >> EVAL_TAC >>
  simp[MEM_APPEND,ffx_cut_def,ffx_revoked_def,rp_address_def]
QED

(* Both numeric receivers offer Nat. Keeping their first field changes the
   denotation of the next send exactly when the supplied value is nonzero. *)
Theorem ifrx_numeric_send:
  AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ ffx_cut) [x] (ifrx_archive b F y))) vat_wire_v
    (LIST_TYPE NUM (9 :: (ffx_receipt (ifrx_clock b) ++ [0; if b then y else y+x])))
Proof
  pure_rewrite_tac[translated_reply_words,ifrx_continue] >>
  Cases_on `b` >> EVAL_TAC >> simp[MEM_APPEND,ffx_cut_def,ffx_revoked_def,rp_address_def]
QED

(* A ground witness is admitted precisely by the new (clock,field,value)
   triple. All four flight grants remain funded in the base cut. *)
Theorem ifrx_ground_send:
  AppReturns (LIST_TYPE NUM (32 :: rp_packet (gift ++ ffx_cut) [x] (ifrx_archive b T y))) vat_wire_v
    (LIST_TYPE NUM (if MEM (ifrx_clock b,y,x) gift
      then 9 :: (ffx_receipt (ifrx_clock b) ++ [1;ifrx_clock b;y;x])
      else df_facts_report [(ifrx_clock b,y,x)]))
Proof
  pure_rewrite_tac[translated_reply_words,ifrx_continue] >>
  Cases_on `b` >> EVAL_TAC >>
  simp[MEM_APPEND,ffx_cut_def,ffx_revoked_def,rp_address_def,ifrx_clock_def] >>
  Cases_on `MEM (5,y,x) gift` >> Cases_on `MEM (6,y,x) gift` >> gvs[] >> EVAL_TAC
QED

Theorem ifrx_changed_clock:
  AppReturns (LIST_TYPE NUM (36 :: ifrx_regraft F T T y)) vat_wire_v
    (LIST_TYPE NUM (frg_success [y] (ifrx_open T T y))) /\
  AppReturns (LIST_TYPE NUM (32 :: rp_packet ([(5,y,x)] ++ ffx_cut) [x] (ifrx_archive F T y))) vat_wire_v
    (LIST_TYPE NUM (9 :: (ffx_receipt 5 ++ [1;5;y;x]))) /\
  AppReturns (LIST_TYPE NUM (32 :: rp_packet ([(5,y,x)] ++ ffx_cut) [x] (ifrx_archive T T y))) vat_wire_v
    (LIST_TYPE NUM (df_facts_report [(6,y,x)])) /\
  AppReturns (LIST_TYPE NUM (32 :: rp_packet ([(6,y,x);(5,y,x)] ++ ffx_cut) [x] (ifrx_archive T T y))) vat_wire_v
    (LIST_TYPE NUM (9 :: (ffx_receipt 6 ++ [1;6;y;x])))
Proof
  conj_tac >- simp[ifrx_move] >>
  mp_tac (Q.INST [`b` |-> `F`,`gift` |-> `[(5,y,x)]`] ifrx_ground_send) >>
  mp_tac (Q.INST [`b` |-> `T`,`gift` |-> `[(5,y,x)]`] ifrx_ground_send) >>
  mp_tac (Q.INST [`b` |-> `T`,`gift` |-> `[(6,y,x);(5,y,x)]`] ifrx_ground_send) >>
  simp[ifrx_clock_def]
QED

(* This flight is independently issued at key 14. The target cut pays all
   four of its endpoint obligations; it still cannot receive a pin issued
   at key 13. Only the captured lexical value supplying the key changes. *)
Definition ifrx_other_flight_def:
  ifrx_other_flight =
    let l = RAdd (RVar 0) (RLit 1); r = RAdd (RLit 1) (RVar 0) in
    df_frame 1 (1 :: df_offer [13] F [] [] l 100 ([F;T],RLit 0))
      1 3 ffx_rows [] [] [] [13] F [] [] l r 100 0 RNat
End

Definition ifrx_other_cut_def:
  ifrx_other_cut = [(0n,14n,100n);(1,14,101);(2,14,202);(3,14,203)]
End

Theorem ifrx_foreign_anchor:
  (?G vs need. frg_flight ifrx_other_flight 203 =
        SOME(G,vs,[14;0;100;202],[1;14;0;1;6;100;101;202;203;0],need) /\
      set need SUBSET set ifrx_other_cut) /\
  AppReturns (LIST_TYPE NUM (36 :: frg_packet ffx_cut ifrx_other_cut (DCPField 0 0)
    203 [y] (ifrx_schema T) (ifrx_flight F) 203 (ifrx_schema T) ifrx_other_flight)) vat_wire_v
    (LIST_TYPE NUM [41;3])
Proof
  `frg_issued ifrx_other_flight` by EVAL_TAC >>
  simp[translated_frg_packet,ifrx_issued] >> EVAL_TAC >> simp[]
QED

(* Agreement of the reported result can be asked independently of the two
   receipts. The numeric replies agree at exactly one possible send. The
   ground replies agree on x precisely when both dependent addresses admit x. *)
Theorem ifrx_numeric_agreement:
  (?v. AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ ffx_cut) [x] (ifrx_archive F F y)))
           vat_wire_v (LIST_TYPE NUM (9::(ffx_receipt 5 ++ [0;v]))) /\
       AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ ffx_cut) [x] (ifrx_archive T F y)))
           vat_wire_v (LIST_TYPE NUM (9::(ffx_receipt 6 ++ [0;v])))) <=> x = 0
Proof
  simp[translated_reply_words,REWRITE_RULE[translated_reply_words] ifrx_numeric_send,
       ifrx_clock_def,ffx_receipt_def]
QED

Theorem ifrx_ground_agreement:
  (?v. AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ ffx_cut) [x] (ifrx_archive F T y)))
           vat_wire_v (LIST_TYPE NUM (9::(ffx_receipt 5 ++ [1;5;y;v]))) /\
       AppReturns (LIST_TYPE NUM (32::rp_packet (gift ++ ffx_cut) [x] (ifrx_archive T T y)))
           vat_wire_v (LIST_TYPE NUM (9::(ffx_receipt 6 ++ [1;6;y;v])))) <=>
       MEM (5,y,x) gift /\ MEM (6,y,x) gift
Proof
  Cases_on `MEM (5,y,x) gift` >> Cases_on `MEM (6,y,x) gift` >>
  simp[translated_reply_words,REWRITE_RULE[translated_reply_words] ifrx_ground_send,
       ifrx_clock_def,ffx_receipt_def,df_facts_report_def]
QED
