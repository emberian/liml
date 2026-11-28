Theory holeFutureReissueExample
Ancestors
  holeFutureExport holeFutureRecutExample holeFutureRecut holeFutureArchiveTransport
  framedFutureExample framedFuturePairExecution framedFuture holeFutureWords holeFutureWire
  replyProtocolObservation replyProtocolService requestMoveExecution vatTranslation
  residentCalculus list

(* Reuse the same resident and input pair at both cuts. The extra captured
   local is a warrant the receiver must ground before it may enter the code. *)
Definition hrx_grounded_def:
  hrx_grounded = hfw_archive 0 1 [RGround (RLit 1) (RLit 13)] [101]
    hfx_source [RVar 0;RLit 11] (hfw_negative [0] [9] [] RPOInvalid RPOInvalid)
End

(* Keep the same two proposed futures and deliberately stale screens at
   both clocks. The frame supplies the lexical clock and captured prefix. *)
Definition hrx_flight_def:
  hrx_flight i path = ff_archive 0 1 [RVar 0]
    (hfw_negative [0] [9] [] RPOInvalid RPOInvalid)
    (rp_archive 203 [47] ffx_schema (ffx_flight i path))
End

local
  open holeFutureReissueLib
  fun issue name opnum role base original =
    case REISSUE role {cut=base,archive=original} of
      Issued {archive,packet,decision,packet_eq,accepted} =>
        let val request = listSyntax.mk_cons(numSyntax.term_of_int opnum,packet)
            val expected = ``AppReturns (LIST_TYPE NUM ^request) vat_wire_v (LIST_TYPE NUM [1])``
        in
          if aconv (concl accepted) expected andalso
             aconv (rhs (concl decision)) ``HFRProof ^archive`` andalso
             aconv (rhs (concl packet_eq)) packet then ()
          else raise Fail ("unexpected reissue proof for " ^ name);
          ignore (save_thm (name ^ "_decision",decision));
          ignore (save_thm (name ^ "_packet",accepted)); decision
        end
    | _ => raise Fail ("expected a reissued packet for " ^ name)
  fun joined name role base archive =
    case REISSUE role {cut=base,archive=archive} of
      Joined th => ignore (save_thm (name,th))
    | _ => raise Fail ("expected joined evidence for " ^ name)
  fun revoked name role base issueDecision =
    case RECHECK role {cut=base,issued=issueDecision} of
      {result=Rejected th, direct, composition} =>
        (ignore (save_thm (name ^ "_replay",th));
         ignore (save_thm (name ^ "_direct",direct));
         ignore (save_thm (name ^ "_compose",composition)))
    | _ => raise Fail ("expected denied admission for " ^ name)
in
  (* A caller can pass the concrete source bytes from the archive exporter.
     The old demonstration had already paid its least distinguishing gift. *)
  val _ = issue "hrx_ordinary_refreshed" 37 Ordinary ``[(4n,8n,11n)]``
            (rhs (concl hfx_archived_source))
  val _ = joined "hrx_ordinary_joined" Ordinary ``[(0n,7n,11n);(1,7,11)]`` ``hfe_half_claim``
  val liveGrounded = issue "hrx_grounded_live" 37 Ordinary ``ffx_cut`` ``hrx_grounded``
  val _ = revoked "hrx_ordinary_revoked" Ordinary ``ffx_revoked`` liveGrounded
  val liveFramed = issue "hrx_framed_refreshed" 38 Framed ``ffx_cut`` ``hrx_flight 2 [T;F]``
  val _ = joined "hrx_framed_joined" Framed ``ffx_cut`` ``hrx_flight 3 [F;T]``
  val _ = revoked "hrx_framed_revoked" Framed ``ffx_revoked`` liveFramed
end
