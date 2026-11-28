structure holeResidentLib :> holeResidentLib =
struct

open HolKernel Parse boolLib bossLib holeResidentTheory

datatype verdict =
    Inconsistent of thm
  | Uniform of {witness : term, observation : term, proof : thm}
  | Ambiguous of {left : term, right : term, proof : thm}

val observer = prim_mk_const {Thy="holeObservation",Name="hpo_observe"}
val treeType = Type.mk_thy_type {Thy="holeProtocol",Tyop="hp_tree",Args=[]}

fun RUN {arity, program, permit, channel} =
  let
    val _ = if type_of program = treeType andalso null (free_vars program) then ()
            else raise mk_HOL_ERR "holeResidentLib" "RUN" "expected a closed resident of type hp_tree"
    val stage = EVAL program
    val residual = rhs (concl stage)
    (* A channel which ignores the parameter word can have a polymorphic
       first argument. Instantiate that argument at the resident word. *)
    val wordTy = listSyntax.mk_list_type numSyntax.num
    val typedChannel = inst (match_type (fst (dom_rng (type_of channel))) wordTy) channel
    val view = mk_icomb (mk_icomb (observer,typedChannel),residual)
    fun anchor lemma proof =
      MATCH_MP (MATCH_MP (SPECL [program,residual] lemma) stage) proof
    val verdict = case holeWitnessLib.CLASSIFY (arity,permit,view) of
        holeWitnessLib.Empty proof => Inconsistent (MATCH_MP hpr_empty_cert proof)
      | holeWitnessLib.Forced {word,value,proof} =>
          Uniform {witness=word,observation=value,proof=anchor hpr_forced_cert proof}
      | holeWitnessLib.Split {left,right,proof} =>
          Ambiguous {left=left,right=right,proof=anchor hpr_split_cert proof}
  in {residual=residual,stage=stage,verdict=verdict} end

end
