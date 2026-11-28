structure holeFutureExportLib :> holeFutureExportLib =
struct
open HolKernel Parse boolLib bossLib

type source = {arity : int, context : term, values : term, protocol : term,
               slots : term, base : term}
type export = {archive : term, packet : term, response : term,
               archive_eq : thm, packet_eq : thm, accepted : thm}

datatype result =
    Unadmitted of thm
  | NoCompletion of thm
  | Stable of {witness : term, proof : thm, certificate : export option}
  | Distinguished of {left : term, right : term, gift : term,
                      left_screen : term, right_screen : term,
                      proof : thm, least : thm, certificate : export}

fun ARCHIVE_JSON ({archive,...}:export) =
  let val words = #1 (listSyntax.dest_list archive)
      fun decimal t = Arbnum.toString (numSyntax.dest_numeral t)
  in "[" ^ String.concatWith "," (map decimal words) ^ "]" end

fun REQUEST_JSON cert =
  "{\"op\":\"verify-hole-future\",\"archive\":" ^ ARCHIVE_JSON cert ^ "}"

fun fapp thy name args =
  list_mk_icomb (prim_mk_const {Thy=thy,Name=name},args)
fun normal t = rhs (concl (EVAL t))
fun fail name msg = raise mk_HOL_ERR "holeFutureExportLib" name msg
val word_ty = listSyntax.mk_list_type numSyntax.num

fun closed_word loc t =
  if null (free_vars t) andalso type_of t = word_ty then t
  else fail loc "expected a closed natural word"

fun literal_words loc t =
  let val words = #1 (listSyntax.dest_list t)
  in if List.all numSyntax.is_numeral words then words
     else fail loc "evaluation did not produce literal natural words"
  end

fun source_args ({arity,context,values,protocol,slots,base}: source) =
  if arity < 0 then fail "source_args" "negative hole arity"
  else if List.exists (not o null o free_vars) [context,values,protocol,slots,base]
       then fail "source_args" "the archived source must be closed"
  else [numSyntax.term_of_int arity,context,values,protocol,slots]

fun package source kind evidence =
  let val args = source_args source
      val archive_eq = EVAL (fapp "holeFutureWords" "hfw_archive"
                             (numSyntax.term_of_int kind :: args @ [evidence]))
      val archive = rhs (concl archive_eq)
      val _ = literal_words "archive" archive
      val packet_eq = EVAL (fapp "holeFutureWords" "hfw_packet" [#base source,archive])
      val packet = rhs (concl packet_eq)
      (* Evaluate the published wire entry point on the actual serialised
         words, so any disagreement in parsing or source recovery is visible. *)
      val _ = literal_words "packet" packet
      val accepted = EVAL (fapp "holeFutureWire" "hfw_wire" [packet])
      val response = rhs (concl accepted)
      val words = literal_words "wire response" response
      val success = case words of tag::rest =>
          aconv tag (numSyntax.term_of_int 1) andalso (kind <> 0 orelse null rest)
        | [] => false
  in if success then SOME {archive=archive,packet=packet,response=response,
                           archive_eq=archive_eq,packet_eq=packet_eq,accepted=accepted}
     else NONE
  end

fun POSITIVE (source:source) {seed,branches} =
  let val seed = normal (closed_word "POSITIVE" seed)
      val branches = closed_word "POSITIVE" branches
      (* The wire splits a word at arity. An undersized seed must not silently
         consume the first branch selector as a hole filling. *)
  in if length (literal_words "seed" seed) <> #arity source then NONE
     else package source 1 (listSyntax.mk_append (seed,branches))
  end

fun source_tree ({context,values,protocol,slots,...}:source) =
  let val literals = fapp "list" "MAP"
           [prim_mk_const {Thy="residentCalculus",Name="RLit"},values]
  in fapp "holeProtocol" "hp_compile" [context,literals,protocol,slots] end

val pruning = fst (strip_comb (lhs (concl (SPEC_ALL holeForecastPruningTheory.hfp_branches_def))))

fun propose_auto source program seed =
  POSITIVE source {seed=seed,branches=normal (mk_icomb (pruning,program))}

fun POSITIVE_AUTO source =
  let val arity = hd (source_args source)
      val seed = ``REPLICATE ^arity 0n``
  in propose_auto source (source_tree source) seed end

fun classify (source:source) propose =
  let val {arity,base,...} = source
      val args = source_args source
      val entry = EVAL (fapp "holeFutureCertificate" "hfc_enter" (args @ [base]))
  in if aconv (rhs (concl entry)) F then Unadmitted entry
     else if not (aconv (rhs (concl entry)) T) then fail "FUTURE" "unresolved source admission"
     else
    let val {context,values,protocol,slots,...} = source
        val program = source_tree source
        val verdict = holeResidentLib.FUTURE {arity=arity,program=program,
                                              permit= ``λw:num list. T``,base=base}
    in case #stability verdict of
      holeResidentLib.NoCompletion th => NoCompletion th
    | holeResidentLib.Stable {witness,proof,...} =>
        Stable {witness=witness,proof=proof,
                certificate=propose program witness}
    | holeResidentLib.Distinguished {left,right,gift,proof,least} =>
        let val recipient = listSyntax.mk_append (gift,base)
            fun screen w = normal (fapp "holeFutureCertificate" "hfc_screen"
                                   [context,values,protocol,slots,w,recipient])
            val ls = screen left and rs = screen right
            val evidence = fapp "holeFutureWords" "hfw_negative" [left,right,gift,ls,rs]
        in case package source 0 evidence of
             SOME certificate => Distinguished {left=left,right=right,gift=gift,
                left_screen=ls,right_screen=rs,proof=proof,least=least,certificate=certificate}
           | NONE => fail "FUTURE" "receiver rejected the solver's distinguished pair"
        end
    end
  end

fun FUTURE source {branches} =
  let val choices = closed_word "FUTURE" branches
  in classify source (fn _ => fn seed => POSITIVE source {seed=seed,branches=choices}) end

fun FUTURE_AUTO source = classify source (propose_auto source)
end
