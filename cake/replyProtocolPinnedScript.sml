Theory replyProtocolPinned
Ancestors
  replyProtocolService replyProtocolRecut replyProtocolCut replyProtocol
  dependentFrameWire dependentFrameWords dependentFrame dependentFrameDemand list

(* At any new fact cut, an admitted flight either reports the exact missing
   flight facts or invokes the authored field schema in the ORIGINAL clock,
   ticket and callback environment. Both halves recheck historical inputs. *)
Theorem rpr_pinned_wire:
  (mode = 1 \/ mode = 2) /\ LENGTH tape = n + 6 /\
  df_run 3 n tape mode i old fresh ds ss historical vs s pre post l r w a B =
    [1;k;src;dst;c;w0;w1;a0;a1;v] ==>
  let flight = df_frame n tape mode i old fresh ds ss vs s pre post l r w 0 B ;
      receipt = [1;k;src;dst;c;w0;w1;a0;a1;v] ;
      debt = df_missing live (df_required 3 mode i old fresh ds ss vs s pre post l r w a B)
  in rp_wire (rp_packet live extra (rp_archive a past p flight)) =
     if NULL debt then
       rp_present (B::rq_context l vs) (v::a0::w0::c::src::vs) live
                  a (past ++ extra) p flight receipt
     else 10::df_facts_report debt
Proof
  strip_tac >>
  `df_run 3 n tape mode i old fresh ds ss live vs s pre post l r w a B =
   if NULL (df_missing live (df_required 3 mode i old fresh ds ss vs s pre post l r w a B))
   then [1;k;src;dst;c;w0;w1;a0;a1;v]
   else df_facts_report (df_missing live (df_required 3 mode i old fresh ds ss vs s pre post l r w a B))`
    by metis_tac[SIMP_RULE (srw_ss()) [LET_THM] rpr_recheck_return] >>
  simp[rp_packet_decodes,rp_resume_def,df_frame_roundtrip,LET_THM] >>
  rw[] >> gvs[rp_from_receipt_def,df_facts_report_def]
QED
