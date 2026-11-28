structure replyProtocolCompareLib :> replyProtocolCompareLib =
struct

open HolKernel Parse boolLib bossLib replyProtocolDecisionTheory
datatype verdict =
    Same of thm
  | Different of {word:term, facts:term, left:thm, right:thm,
                  distinction:thm, shorter:thm, proof:thm}

fun error message = raise mk_HOL_ERR "replyProtocolCompareLib" "COMPARE" message
fun object thy name = prim_mk_const {Thy=thy,Name=name}
val bad = object "replyProtocolDecision" "rpd_bad"
val same = object "replyProtocolDecision" "rpd_same"
val observe = object "replyProtocolDecision" "rpd_observe"
val describe = object "replyProtocolObservation" "rpo_describe"
val needs = object "replyProtocolObservation" "rpo_needs"
val depth = object "replyProtocolDepth" "rpd_depth"
val wordTy = listSyntax.mk_list_type numSyntax.num
val constantView = mk_abs(mk_var("w",wordTy),T)
fun evaluated tm = rhs (concl (EVAL tm))

fun COMPARE tm =
  let
    val (head,args) = strip_comb tm
    val _ = if same_const head same andalso length args = 6 andalso null (free_vars tm)
            then () else error "expected a closed rpd_same proposition"
    val l = List.take(args,3) and r = List.drop(args,3)
    val maxDepth = numSyntax.mk_max (mk_comb(depth,List.last l),mk_comb(depth,List.last r))
    val depthEq = EVAL maxDepth
    val bound = numSyntax.int_of_term (rhs (concl depthEq))
    val pred = list_mk_comb(bad,args)
    fun atSuccessor theorem n =
      REWRITE_RULE [SYM (numLib.num_CONV (numSyntax.term_of_int n))]
                   (SPEC (numSyntax.term_of_int (n-1)) theorem)
    fun witness n covered word =
      let
        val shorter = case covered of
            NONE => prove(list_mk_comb(object "replyProtocolDecision" "rpd_before",
                                       args @ [numSyntax.zero_tm]), REWRITE_TAC [rpd_before_zero])
          | SOME previous => MATCH_MP (atSuccessor rpd_before_suc n) previous
        fun demand side = mk_icomb(needs,list_mk_comb(describe,side @ [word]))
        val full = evaluated (listSyntax.mk_append(demand l,demand r))
        val empty = listSyntax.mk_list([],listSyntax.dest_list_type (type_of full))
        fun run side fs = EVAL (list_mk_comb(observe,side @ [word,fs]))
        fun probe fs =
          let val left = run l fs and right = run r fs
              val different = mk_neg(mk_eq(lhs(concl left),lhs(concl right)))
          in if aconv (rhs(concl left)) (rhs(concl right)) then NONE
             else let val distinction = prove(different, PURE_REWRITE_TAC [left,right] >> EVAL_TAC)
                  in SOME (Different {word=word,facts=fs,left=left,right=right,
                    distinction=distinction,shorter=shorter,proof=MATCH_MP rpd_observed_difference distinction}) end
          end
      in case probe empty of SOME result => result
         | NONE => (case probe full of SOME result => result
                    | NONE => error "descriptor difference did not produce a separating cut")
      end
    fun search n covered =
      case holeWitnessLib.CLASSIFY (n,pred,constantView) of
        holeWitnessLib.Empty absent =>
          let val next = case covered of
                  NONE => MATCH_MP rpd_cover_zero absent
                | SOME previous =>
                    MATCH_MP (atSuccessor rpd_cover_step n) (CONJ previous absent)
          in if n < bound then search (n+1) (SOME next)
             else Same (prove(tm,PURE_REWRITE_TAC [rpd_certificate,depthEq] >> ACCEPT_TAC next))
          end
      | holeWitnessLib.Forced {word,...} => witness n covered word
      | holeWitnessLib.Split _ => error "constant classification view unexpectedly split"
  in search 0 NONE end

fun COMPARE_CONV tm =
  case COMPARE tm of Same proof => EQT_INTRO proof
    | Different {proof,...} => EQF_INTRO proof

val COMPARE_TAC = W (fn (_,goal) =>
  if is_neg goal then CONV_TAC (RAND_CONV COMPARE_CONV) >> simp[]
  else CONV_TAC COMPARE_CONV)

end
