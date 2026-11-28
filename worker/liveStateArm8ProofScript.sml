(*
  The end-to-end theorem for the shipped ARMv8 worker: CakeML's compiler
  correctness theorem applied to the machine code that the in-logic compiler
  produced for liveState_prog, composed with the whole-program specification.
*)
Theory liveStateArm8Proof
Ancestors
  semanticsProps backendProof arm8_configProof liveState liveStateServe liveStateProg
  liveStateArm8Compile
Libs
  preamble

val liveState_io_events_def =
  new_specification("liveState_arm8_io_events_def",["liveState_arm8_io_events"],
  liveState_semantics |> Q.GENL[`cl`,`fs`,`text`]
  |> SIMP_RULE bool_ss [SKOLEM_THM,Once(GSYM RIGHT_EXISTS_IMP_THM)]);

val (liveState_sem,liveState_output) =
  liveState_io_events_def |> SPEC_ALL |> UNDISCH |> CONJ_PAIR
val (liveState_not_fail,liveState_sem_sing) = liveState_sem
  |> SRULE [liveState_arm8_compiled,ml_progTheory.prog_syntax_ok_semantics]
  |> MATCH_MP semantics_prog_Terminate_not_Fail |> CONJ_PAIR

val compile_correct_applied =
  MATCH_MP compile_correct (cj 1 liveState_arm8_compiled)
  |> SIMP_RULE(srw_ss())[LET_THM,ml_progTheory.init_state_env_thm,GSYM AND_IMP_INTRO]
  |> C MATCH_MP liveState_not_fail
  |> C MATCH_MP arm8_backend_config_ok
  |> REWRITE_RULE[liveState_sem_sing,AND_IMP_INTRO]
  |> REWRITE_RULE[Once (GSYM AND_IMP_INTRO)]
  |> C MATCH_MP (CONJ(UNDISCH arm8_machine_config_ok)(UNDISCH arm8_init_ok))
  |> DISCH(#1(dest_imp(concl arm8_init_ok)))
  |> REWRITE_RULE[AND_IMP_INTRO]

(* Every behaviour of the machine code is the specified run, or a prefix of
   it that ends by running out of memory. *)
Theorem liveState_arm8_compiled_thm =
  CONJ compile_correct_applied liveState_output
  |> DISCH_ALL
  |> check_thm

(* The same, read as packets: when standard input consists of the request
   lines for reqs, standard output is the reply lines of the HOL run. *)
Theorem liveState_arm8_replies =
  liveState_arm8_compiled_thm
  |> Q.INST [`text` |-> `explode (concat (MAP ws_show reqs))`]
  |> SIMP_RULE (srw_ss()) [ws_lines_show, ws_outs_show]
