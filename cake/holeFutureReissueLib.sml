structure holeFutureReissueLib :> holeFutureReissueLib =
struct
open HolKernel Parse boolLib bossLib

datatype role = Ordinary | Framed
type issue = {archive : term, packet : term, decision : thm,
              packet_eq : thm, accepted : thm}
datatype result = Rejected of thm | Joined of thm | Issued of issue

fun fail loc reason = raise mk_HOL_ERR "holeFutureReissueLib" loc reason
fun constant thy name = prim_mk_const {Thy = thy, Name = name}
fun sender Ordinary = constant "holeFutureArchiveTransport" "hfr_archive"
  | sender Framed = constant "framedFuturePairTransport" "ffr_check"
fun constructor name = constant "holeFutureRecut" name

val word_ty = listSyntax.mk_list_type numSyntax.num
val fact_ty = pairSyntax.mk_prod (numSyntax.num, pairSyntax.mk_prod (numSyntax.num, numSyntax.num))
val cut_ty = listSyntax.mk_list_type fact_ty

fun check_term loc arg ty t =
  if type_of t <> ty then fail loc (arg ^ " has the wrong HOL type")
  else if not (null (free_vars t)) then fail loc (arg ^ " must be closed")
  else ()

fun literal_word loc t =
  if listSyntax.is_list t andalso type_of t = word_ty andalso
     List.all numSyntax.is_numeral (#1 (listSyntax.dest_list t))
  then () else fail loc "expected a literal list of natural words"

fun issued_payload loc status =
  case strip_comb status of
    (h,[a]) => if aconv h (constructor "HFRProof") then (literal_word loc a; a)
               else fail loc "expected an issue decision"
  | _ => fail loc "expected an issue decision"

(* These rules connect the sender proof to the existing receiver closure. *)
fun native_acceptance Ordinary decision =
      REWRITE_RULE [GSYM holeFutureExecutionTheory.translated_hfw_words]
        (MATCH_MP holeFutureArchiveTransportTheory.hfr_archive_sound decision)
  | native_acceptance Framed decision =
      REWRITE_RULE [GSYM framedFutureExecutionTheory.translated_ff_words]
        (CONJUNCT1 (MATCH_MP framedFuturePairTransportTheory.ffr_verified decision))

fun REISSUE role {cut,archive} =
  let
    val _ = check_term "REISSUE" "cut" cut_ty cut
    val _ = check_term "REISSUE" "archive" word_ty archive
    val decision = EVAL (list_mk_comb (sender role,[cut,archive]))
    val status = rhs (concl decision)
  in
    if aconv status (constructor "HFRRejected") then Rejected decision
    else if aconv status (constructor "HFRJoined") then Joined decision
    else
      let
        val next = issued_payload "REISSUE" status
        val packet_eq = EVAL (list_mk_comb (constant "holeFutureWords" "hfw_packet",[cut,next]))
        val packet = rhs (concl packet_eq)
        val _ = literal_word "REISSUE" packet
        val accepted = REWRITE_RULE [packet_eq] (native_acceptance role decision)
      in
        Issued {archive=next,packet=packet,decision=decision,packet_eq=packet_eq,accepted=accepted}
      end
  end

fun decision_of (Rejected th) = th
  | decision_of (Joined th) = th
  | decision_of (Issued event) = #decision event

fun composition_rule Ordinary = holeFutureArchiveTransportTheory.hfr_archive_compose
  | composition_rule Framed = framedFuturePairTransportTheory.ffr_move_twice

fun RECHECK role {cut,issued} =
  let
    val loc = "RECHECK"
    val _ = check_term loc "cut" cut_ty cut
    val _ = if null (hyp issued) andalso null (free_vars (concl issued)) then ()
            else fail loc "the earlier decision must be closed and unconditional"
    val (call,status) = boolSyntax.dest_eq (concl issued)
      handle HOL_ERR _ => fail loc "expected an issue decision equation"
    val _ = case strip_comb call of
        (h,[_,_]) => if aconv h (sender role) then ()
                     else fail loc "the earlier decision used a different sender"
      | _ => fail loc "expected an archive reissue application"
    val intermediate = issued_payload loc status
    val result = REISSUE role {cut=cut,archive=intermediate}
    val equality = MATCH_MP (composition_rule role) issued
    val composition = PART_MATCH lhs equality (lhs (concl (decision_of result)))
    val direct = TRANS (SYM composition) (decision_of result)
  in
    {result=result,composition=composition,direct=direct}
  end
end
