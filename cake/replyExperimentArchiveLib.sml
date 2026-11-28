structure replyExperimentArchiveLib :> replyExperimentArchiveLib =
struct
open HolKernel Parse boolLib bossLib

type endpoint = {archive : term, cut : term}
datatype comparison =
    Unavailable of {left_read : thm, right_read : thm}
  | Same of {policies : thm, source : thm}
  | Different of {word : term, tape : term, separation : thm,
                  left_replay : thm, right_replay : thm, source : thm}

val reader = prim_mk_const {Thy="replyExperimentMachine", Name="rem_read"}

fun fail msg = raise mk_HOL_ERR "replyExperimentArchiveLib" "COMPARE" msg

fun read ({archive,cut}:endpoint) =
  let val input = list_mk_comb(reader,[archive,cut])
        handle HOL_ERR _ => fail "expected archive words and a receiving cut of fact triples"
      val _ = if null (free_vars input) then () else fail "the archive and receiving cut must be closed"
      val result = EVAL input
      val value = rhs (concl result)
      val _ = if optionSyntax.is_some value orelse optionSyntax.is_none value then ()
              else fail "archive admission did not reduce"
  in result end

fun accepted th = optionSyntax.is_some (rhs (concl th))

fun concrete read_thm trace_thm =
  MATCH_MP (iffRL (MATCH_MP replyExperimentMachineTheory.rem_read_tape read_thm)) (SYM trace_thm)

fun COMPARE a b =
  let val left = read a
      val right = read b
  in
    if accepted left andalso accepted right then
      let val readings = CONJ left right
          val equivalent = MATCH_MP replyExperimentMachineUniversalTheory.rem_funded_equivalence readings
      in
        case replyExperimentSymbolicLib.COMPARE (lhs (concl equivalent)) of
          replyExperimentSymbolicLib.Same source =>
            Same {policies=EQ_MP equivalent source,source=source}
        | replyExperimentSymbolicLib.Different witness =>
            let val separates = MATCH_MP replyExperimentMachineUniversalTheory.rem_funded_separates readings
                val separation = MATCH_MP (iffLR separates) (#distinction witness)
            in Different {word= #word witness,tape= #tape witness,separation=separation,
                          left_replay=concrete left (#left witness),right_replay=concrete right (#right witness),
                          source= #proof witness}
            end
      end
    else Unavailable {left_read=left,right_read=right}
  end
end
