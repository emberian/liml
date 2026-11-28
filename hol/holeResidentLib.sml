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
    val fixedWord = inst (match_type (fst (dom_rng (type_of channel))) wordTy) channel
    fun secondArgument ty = fst (dom_rng (snd (dom_rng ty)))
    val descriptorTy = secondArgument (fst (dom_rng (type_of observer)))
    val typedChannel = inst (match_type (secondArgument (type_of fixedWord)) descriptorTy) fixedWord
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

datatype stability =
    NoCompletion of thm
  | Stable of {witness : term, guarded : term, proof : thm}
  | Distinguished of {left : term, right : term, gift : term, proof : thm, least : thm}

fun FUTURE {arity, program, permit, base} =
  let
    fun object thy name = prim_mk_const {Thy=thy,Name=name}
    val channel = mk_icomb (object "holeDonation" "hd_channel",base)
    val {stage,residual,verdict} = RUN {arity=arity,program=program,permit=permit,channel=channel}
    fun packed word = mk_icomb (object "holeProtocol" "hp_pack",
      list_mk_comb (object "holeProtocol" "hp_run",
        [mk_comb (object "requestTransport" "rq_env",word),program]))
    val stability = case verdict of
        Inconsistent proof => NoCompletion proof
      | Uniform {witness,observation,proof} =>
          Stable {witness=witness,guarded=observation,
            proof=MATCH_MP holeDonationTheory.hd_resident_stable_hit (CONJUNCT2 (CONJUNCT2 proof))}
      | Ambiguous {left,right,proof} =>
          let val probe = list_mk_icomb (object "holeDonation" "hd_probe", [base,packed left,packed right])
              val giftEq = EVAL probe
              val split = MATCH_MP holeDonationTheory.hd_resident_probe proof
              val least = MATCH_MP holeDonationTheory.hd_resident_least proof
              fun concrete th = BETA_RULE (PURE_REWRITE_RULE [boolTheory.LET_THM,giftEq] th)
          in Distinguished {left=left,right=right,gift=rhs (concl giftEq),
                            proof=concrete split,least=concrete least} end
  in {residual=residual,stage=stage,stability=stability} end

end
