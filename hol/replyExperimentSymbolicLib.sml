structure replyExperimentSymbolicLib :> replyExperimentSymbolicLib =
struct

open HolKernel Parse boolLib bossLib
open replyAdaptiveCutsTheory replyExperimentWordTheory

datatype verdict =
    Same of thm
  | Different of {word:term, tape:term, tape_proof:thm,
                  left:thm, right:thm, distinction:thm, proof:thm}

fun fail msg = raise mk_HOL_ERR "replyExperimentSymbolicLib" "COMPARE" msg
fun constant thy name = prim_mk_const {Thy=thy,Name=name}
val wordTy = listSyntax.mk_list_type numSyntax.num
val constantView = mk_abs (mk_var ("word",wordTy),T)
val trace = constant "replyAdaptive" "rpa_trace"
val tapeAt = constant "replyExperimentWord" "rew_tape"

fun COMPARE tm =
  let
    val _ = if null (free_vars tm) then () else fail "expected a closed pinned comparison"
    val certificate = PART_MATCH lhs rew_source_complete tm
        handle HOL_ERR _ => fail "expected rac_same applied to two explicit source pins and states"
    val (w,body) = dest_forall (rhs (concl certificate))
    val (lengthEq,good) = dest_imp body
    val boundEq = EVAL (rhs lengthEq)
    val normCertificate = CONV_RULE
      (RAND_CONV (BINDER_CONV (LAND_CONV (RAND_CONV (REWR_CONV boundEq))))) certificate
    val n = rhs (concl boundEq)
    val _ = if numSyntax.is_numeral n then () else fail "the remaining source depth did not evaluate"
    val bad = dest_neg good
    val (pred,wordVar) = dest_comb bad
    val _ = if aconv w wordVar then () else fail "unexpected word certificate"
    val pinStates = snd (strip_comb tm)
    fun counterexample word =
      let
        val (_,prefix) = strip_comb pred
        val tapeProof = EVAL (list_mk_comb (tapeAt,prefix @ [word]))
        val tape = optionSyntax.dest_some (rhs (concl tapeProof))
          handle HOL_ERR _ => fail "counterexample word did not produce a concrete separating tape"
        fun replay [pin,state] = EVAL (list_mk_comb (trace,[pin,state,tape]))
          | replay _ = fail "expected two pinned state arguments"
        val left = replay (List.take(pinStates,2))
        val right = replay (List.drop(pinStates,2))
        val different = mk_neg (mk_eq(lhs (concl left),lhs (concl right)))
        val distinction = prove(different,PURE_REWRITE_TAC [left,right] >> EVAL_TAC)
        val equalOnTape = SPEC tape (PURE_REWRITE_RULE [rac_same_def] (ASSUME tm))
        val proof = NOT_INTRO (DISCH tm (MP (NOT_ELIM distinction) equalOnTape))
      in Different {word=word,tape=tape,tape_proof=tapeProof,left=left,right=right,
                    distinction=distinction,proof=proof} end
  in
    case holeWitnessLib.CLASSIFY (numSyntax.int_of_term n,pred,constantView) of
        holeWitnessLib.Empty absent =>
          Same (EQ_MP (SYM normCertificate) absent)
      | holeWitnessLib.Forced {word,...} => counterexample word
      | holeWitnessLib.Split _ => fail "a constant classifier observation split"
  end

fun COMPARE_CONV tm =
  case COMPARE tm of
      Same proof => EQT_INTRO proof
    | Different {proof,...} => EQF_INTRO proof

val COMPARE_TAC = W (fn (_,goal) =>
  if is_neg goal then CONV_TAC (RAND_CONV COMPARE_CONV) >> simp[]
  else CONV_TAC COMPARE_CONV)

end
