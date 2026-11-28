(*
  Test-only twin of the shipped worker: every check accepts. Used by the always-accept test; never shipped as the worker.
*)
Theory liveStateLaxProg
Ancestors
  liveStateServe cfApp basis_ffi
Libs
  preamble basis

val _ = translation_extends "liveStateServe";

Quote add_cakeml:
  fun main u = serve True ws_init (TextIO.openStdIn ())
End

val st1 = get_ml_prog_state ();

(* What the whole program writes to standard output, for any standard input. *)
Theorem main_spec:
  stdin_content fs = SOME text ==>
  app (p:'ffi ffi_proj) ^(fetch_v "main" st1) [Conv NONE []]
    (STDIO fs)
    (POSTv uv. &UNIT_TYPE () uv *
       STDIO (add_stdout (fastForwardFD fs 0)
                (concat (ws_outs T ws_init (lines_of_gen #"\n" (implode text))))))
Proof
  strip_tac \\ xcf "main" st1
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ xlet `POSTv is. STDIO fs * INSTREAM_STR 0 is text fs`
  >- (xapp_spec openStdIn_spec_str \\ simp [] \\ xsimpl)
  \\ xlet_auto >- (xcon \\ xsimpl)
  \\ xapp_spec serve_spec
  \\ qexistsl [`emp`, `ws_init`, `lines_of_gen #"\n" (implode text)`, `T`, `fs`, `0`]
  \\ simp [fetch "liveStateServe" "ws_init_v_thm", BOOL_def,
           semanticPrimitivesTheory.Boolv_def, INSTREAM_LINES_def]
  \\ xsimpl
  \\ rpt conj_tac
  >- EVAL_TAC
  >- (qexists_tac `text` \\ xsimpl)
  \\ rw [] \\ xsimpl
QED

Theorem main_whole_prog_spec:
  stdin_content fs = SOME text ==>
  whole_prog_spec ^(fetch_v "main" st1) cl fs NONE
    ((=) (add_stdout (fastForwardFD fs 0)
            (concat (ws_outs T ws_init (lines_of_gen #"\n" (implode text))))))
Proof
  strip_tac \\ simp [whole_prog_spec_def]
  \\ qmatch_goalsub_abbrev_tac `fs1 = _ with numchars := _`
  \\ qexists_tac `fs1`
  \\ simp [Abbr`fs1`, GSYM add_stdo_with_numchars, GSYM fastForwardFD_with_numchars,
           with_same_numchars]
  \\ match_mp_tac (MP_CANON (MATCH_MP app_wgframe (UNDISCH main_spec)))
  \\ xsimpl
QED

val (sem_thm,prog_tm) = whole_prog_thm st1 "main" (UNDISCH main_whole_prog_spec);

Definition liveStateLax_prog_def:
  liveStateLax_prog = ^prog_tm
End

Theorem liveStateLax_semantics =
  sem_thm |> REWRITE_RULE[GSYM liveStateLax_prog_def]
  |> DISCH_ALL |> SIMP_RULE(srw_ss())[AND_IMP_INTRO,GSYM CONJ_ASSOC]
