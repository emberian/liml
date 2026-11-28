(*
  The journaling shim, proved against CakeML's interaction-tree semantics.

  `input_body` (vatProgTheory) is the body of the CakeML function `input`.
  The theorem is about that code inside an arbitrary surrounding program:
  any store, any environment that binds `buf` and `nil`, any expression
  continuation `cs`, any declaration continuation `dcs`.

  It says the code has exactly two ways through it.  Given a journal record
  (jget replies with tag 1) it finishes at once.  Otherwise it asks `recv`
  for a live input, and the bytes it then hands to `jput` are exactly the
  record that, read back through jget on another machine, puts the program
  in the same small-step state: same store, same environment, same
  continuation.  So a run through the shim and the replay of its journal
  have equal residual interaction trees.
*)
Theory vatShim
Ancestors
  itree itreeResidual ast namespace semanticPrimitives itree_semantics
  itree_semanticsProps vatProg
Libs
  preamble

(* ---------- stepping lemmas for step_until_halt / interp ---------- *)

Theorem step_until_halt_Dffi:
  step_until_halt benv (Dffi st ev locs p c) = Act st ev locs p c
Proof
  simp[step_until_halt_def] >> DEEP_INTRO_TAC some_intro >> rw[is_halt_def]
QED

Theorem step_n_until_halt:
  ∀k X. step_until_halt benv (step_n benv k X) = step_until_halt benv X
Proof
  Induct >> rw[step_n_def] >>
  Cases_on `X` >> gvs[step_n_def, step_until_halt_take_step, is_halt_def]
QED

Theorem interp_step_n:
  interp benv (step_n benv k X) = interp benv X
Proof
  once_rewrite_tac[interp] >> simp[step_n_until_halt]
QED

Theorem step_n_pos:
  0 < k ⇒
  step_n benv k (Dstep st dev c) = step_n benv (k - 1) (dstep benv st dev c)
Proof
  Cases_on `k` >> simp[step_n_def]
QED

Theorem env_with_v[local,simp]:
  (env with v := env.v) = (env:v sem_env)
Proof
  simp[sem_env_component_equality]
QED

Theorem word8_chars[local]:
  ∀ws:word8 list. MAP (λc. n2w (ORD c)) (MAP (λw. CHR (w2n w)) ws) = ws
Proof
  Induct >> simp[ORD_CHR, w2n_lt_256]
QED

Theorem dstep_Exp:
  dstep benv st (ExpVal env (Exp e) cs locs p) dcs =
    case estep (env, st.refs, Exp e, cs) of
    | Estep (env', refs', ev', ec') =>
        Dstep (st with refs := refs') (ExpVal env' ev' ec' locs p) dcs
    | Etype_error => Dtype_error
    | Edone => Ddone
    | Effi s ws1 ws2 n env' refs' ec' =>
        Dffi (st with refs := refs') (s, ws1, ws2, n, env', ec') locs p dcs
Proof
  Cases_on `cs` >> simp[dstep_def] >> rpt (CASE_TAC >> simp[])
QED

Theorem dstep_Val:
  dstep benv st (ExpVal env (Val v) (c::cs) locs p) dcs =
    case estep (env, st.refs, Val v, c::cs) of
    | Estep (env', refs', ev', ec') =>
        Dstep (st with refs := refs') (ExpVal env' ev' ec' locs p) dcs
    | Etype_error => Dtype_error
    | Edone => Ddone
    | Effi s ws1 ws2 n env' refs' ec' =>
        Dffi (st with refs := refs') (s, ws1, ws2, n, env', ec') locs p dcs
Proof
  simp[dstep_def] >> rpt (CASE_TAC >> simp[])
QED

Theorem lupdate_same:
  ∀l n x. n < LENGTH l ∧ EL n l = x ⇒ LUPDATE x n l = l
Proof
  rw[LIST_EQ_REWRITE, EL_LUPDATE] >> rw[]
QED

Theorem lupdate_twice:
  ∀l n a b. LUPDATE a n (LUPDATE b n l) = LUPDATE a n l
Proof
  Induct >> rw[LUPDATE_def] >> Cases_on `n` >> rw[LUPDATE_def]
QED

Theorem step_until_halt_n:
  step_n benv k X = Dffi st ev locs p c ⇒
  step_until_halt benv X = Act st ev locs p c
Proof
  metis_tac[step_n_until_halt, step_until_halt_Dffi]
QED

Theorem interp_n:
  step_n benv k X = Y ⇒ interp benv X = interp benv Y
Proof
  metis_tac[interp_step_n]
QED

Theorem dst_with_refs[local,simp]:
  (dst with refs := dst.refs) = (dst:dstate)
Proof
  simp[dstate_component_equality]
QED

val jput_tm = ``App (FFI «jput») [App CopyAw8Str [Var (Short «buf»);
                  Lit (IntLit 0); Lit (IntLit 64)]; Var (Short «nil»)]``;
val upd_tm = ``Let NONE (App Aw8update [Var (Short «buf»); Lit (IntLit 0);
                  Lit (Word8 1w)]) ^jput_tm``;
val live_tm = ``Let NONE (App (FFI «recv») [Lit (StrLit «»);
                  Var (Short «buf»)]) ^upd_tm``;
val rest_tm = ``If (App Equality [App Aw8sub [Var (Short «buf»);
                  Lit (IntLit 0)]; Lit (Word8 1w)]) (Con NONE []) ^live_tm``;

(* ---------- the shim ---------- *)

(* the state in which the shim returns: buffer holds record r *)
Definition shim_done_def:
  shim_done dst env cs locs p dcs lb r =
    Dstep (dst with refs := LUPDATE (W8array r) lb dst.refs)
          (ExpVal env (Val (Conv NONE [])) cs locs p) dcs
End

(* the shim is about to run: its body is the expression under evaluation *)
Definition shim_start_def:
  shim_start dst env cs locs p dcs =
    Dstep dst (ExpVal env (Exp input_body) cs locs p) dcs
End

(* what the surrounding program must provide *)
Definition shim_ready_def:
  shim_ready (dst:dstate) (env:v sem_env) lb ln b ⇔
    nsLookup env.v (Short «buf») = SOME (Loc T lb) ∧
    nsLookup env.v (Short «nil») = SOME (Loc T ln) ∧
    lb < LENGTH dst.refs ∧ EL lb dst.refs = W8array b ∧ LENGTH b = 64 ∧
    ln < LENGTH dst.refs ∧ EL ln dst.refs = W8array []
End

val step_defs = [
  step_n_pos, dstep_Exp, dstep_Val, estep_def, push_def, return_def, continue_def,
  application_def, getOpClass_def, do_app_def, store_lookup_def,
  store_assign_def, store_v_same_type_def, EL_LUPDATE, do_eq_def,
  lit_same_type_def, do_if_def, nsOptBind_def, do_con_check_def,
  build_conv_def, copy_array_def, ws_to_chars_def, lupdate_twice,
  step_n_same];

Theorem shim_to_jget:
  shim_ready dst env lb ln b ⇒
  ∃env1 cs1.
    step_until_halt benv (shim_start dst env cs locs p dcs) =
      Act dst (ExtCall «jget», [], b, lb, env1, cs1) locs p dcs ∧
    (* a journal record: return at once *)
    (∀r. LENGTH r = 64 ∧ HD r = 1w ⇒
       interp benv
         (Dstep (dst with refs := LUPDATE (W8array r) lb dst.refs)
            (ExpVal env1 (Val (Conv NONE [])) cs1 locs p) dcs) =
       interp benv (shim_done dst env cs locs p dcs lb r)) ∧
    (* journal exhausted: ask for live input *)
    (∀r. LENGTH r = 64 ∧ HD r ≠ 1w ⇒
       ∃env2 cs2.
         step_until_halt benv
           (Dstep (dst with refs := LUPDATE (W8array r) lb dst.refs)
              (ExpVal env1 (Val (Conv NONE [])) cs1 locs p) dcs) =
         Act (dst with refs := LUPDATE (W8array r) lb dst.refs)
           (ExtCall «recv», [], r, lb, env2, cs2) locs p dcs ∧
         ∀r'. LENGTH r' = 64 ⇒
           ∃env3 cs3.
             step_until_halt benv
               (Dstep (dst with refs := LUPDATE (W8array r') lb dst.refs)
                  (ExpVal env2 (Val (Conv NONE [])) cs2 locs p) dcs) =
             Act (dst with refs := LUPDATE (W8array (1w::TL r')) lb dst.refs)
               (ExtCall «jput», 1w::TL r', [], ln, env3, cs3) locs p dcs ∧
             interp benv
               (Dstep (dst with refs :=
                         LUPDATE (W8array []) ln
                           (LUPDATE (W8array (1w::TL r')) lb dst.refs))
                  (ExpVal env3 (Val (Conv NONE [])) cs3 locs p) dcs) =
             interp benv (shim_done dst env cs locs p dcs lb (1w::TL r')))
Proof
  simp[shim_ready_def, shim_start_def, shim_done_def, input_body_def] >>
  strip_tac >>
  `ln ≠ lb` by (strip_tac >> gvs[]) >>
  qexistsl_tac [`env`, `(Clet NONE ^rest_tm, env)::cs`] >>
  rpt conj_tac
  >- (irule step_until_halt_n >> qexists_tac `40` >> simp step_defs)
  >- (rw[] >> irule interp_n >> qexists_tac `13` >> simp step_defs >>
      simp[step_n_def])
  >- (
    rw[] >>
    qexistsl_tac [`env`, `(Clet NONE ^upd_tm, env)::cs`] >>
    conj_tac
    >- (irule step_until_halt_n >> qexists_tac `40` >> simp step_defs) >>
    rw[] >>
    qexistsl_tac [`env`, `cs`] >>
    `LUPDATE 1w 0 r' = 1w::TL r'` by (Cases_on `r'` >> gvs[LUPDATE_def]) >>
    conj_tac
    >- (irule step_until_halt_n >> qexists_tac `60` >>
        simp (word8_chars :: TAKE_LENGTH_TOO_LONG :: step_defs)) >>
    AP_TERM_TAC >> simp[dstate_component_equality] >>
    irule lupdate_same >> simp[EL_LUPDATE])
QED

(* The shim as an interaction tree, with the surrounding program as the
   continuation. *)
Theorem shim_tree:
  shim_ready dst env lb ln b ⇒
  ∃k1.
    interp benv (shim_start dst env cs locs p dcs) =
      Vis (ExtCall «jget», [], b) k1 ∧
    (∀r. LENGTH r = 64 ∧ HD r = 1w ⇒
       k1 (INR r) = interp benv (shim_done dst env cs locs p dcs lb r)) ∧
    (∀r. LENGTH r = 64 ∧ HD r ≠ 1w ⇒
       ∃k2. k1 (INR r) = Vis (ExtCall «recv», [], r) k2 ∧
            ∀r'. LENGTH r' = 64 ⇒
              ∃k3. k2 (INR r') = Vis (ExtCall «jput», 1w::TL r', []) k3 ∧
                   k3 (INR []) =
                     interp benv
                       (shim_done dst env cs locs p dcs lb (1w::TL r')))
Proof
  strip_tac >> `LENGTH b = 64` by gvs[shim_ready_def] >>
  drule shim_to_jget >>
  disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] strip_assume_tac) >>
  simp[Once interp] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  simp[Once interp] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  simp[Once interp, lupdate_twice] >>
  `LENGTH (TL r') = 63` by (Cases_on `r'` >> gvs[]) >> simp[]
QED

(* One input, live or replayed: same residual tree, and the live run hands
   jput exactly the record that the replay reads. *)
Theorem shim_replay:
  shim_ready dst env lb ln b ∧ LENGTH q = 63 ∧ LENGTH r0 = 64 ∧ HD r0 ≠ 1w ⇒
  follow (interp benv (shim_start dst env cs locs p dcs)) [INR (1w::q)] =
    SOME (interp benv (shim_done dst env cs locs p dcs lb (1w::q))) ∧
  follow (interp benv (shim_start dst env cs locs p dcs))
    [INR r0; INR (x::q); INR []] =
    SOME (interp benv (shim_done dst env cs locs p dcs lb (1w::q))) ∧
  asked (interp benv (shim_start dst env cs locs p dcs))
    [INR r0; INR (x::q); INR []] =
    [(ExtCall «jget», [], b); (ExtCall «recv», [], r0);
     (ExtCall «jput», 1w::q, [])]
Proof
  strip_tac >> drule shim_tree >>
  disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] strip_assume_tac) >>
  first_assum (qspec_then `1w::q` mp_tac) >>
  first_x_assum (qspec_then `r0` mp_tac) >>
  simp[] >> rpt strip_tac >>
  first_x_assum (qspec_then `x::q` mp_tac) >> simp[] >> strip_tac >>
  gvs[follow_def, asked_def]
QED

(* ---------- whole runs ---------- *)

(* `replays benv t as bs j`: the answer list `as` is a run of tree t in which
   every pass through the shim took a live input and journalled it; `bs` is
   the run in which the same passes read those records back; j is the
   journal, oldest record first.  Any other call gets the same answer in
   both runs and is not a journal call. *)
Inductive replays:
  (∀benv t. replays benv t [] [] []) ∧
  (∀benv dst env cs locs p dcs lb ln b q r0 x as bs j.
     shim_ready dst env lb ln b ∧ LENGTH q = 63 ∧ LENGTH r0 = 64 ∧
     HD r0 ≠ 1w ∧
     replays benv (interp benv (shim_done dst env cs locs p dcs lb (1w::q)))
       as bs j ⇒
     replays benv (interp benv (shim_start dst env cs locs p dcs))
       (INR r0 :: INR (x::q) :: INR [] :: as) (INR (1w::q) :: bs)
       ((1w::q) :: j)) ∧
  (∀benv e k a as bs j.
     FST e ≠ ExtCall «jget» ∧ FST e ≠ ExtCall «jput» ∧
     replays benv (k a) as bs j ⇒
     replays benv (Vis e k) (a::as) (a::bs) j)
End

(* the records handed to jput along a run *)
Definition journal_written_def:
  journal_written t as =
    MAP (λe. FST (SND e)) (FILTER (λe. FST e = ExtCall «jput») (asked t as))
End

(* the replies given to jget along a run *)
Definition journal_read_def:
  journal_read t as =
    MAP SND (FILTER (λ(e,a). FST e = ExtCall «jget») (ZIP (asked t as, as)))
End

Theorem replays_follow:
  ∀benv t as bs j.
    replays benv t as bs j ⇒
    follow t as = follow t bs ∧
    journal_written t as = j ∧
    journal_read t bs = MAP INR j ∧
    (fits t as ⇒ fits t bs)
Proof
  ho_match_mp_tac replays_ind >> rpt conj_tac
  >- simp[follow_def, asked_def, journal_written_def, journal_read_def, fits_def]
  >- (
    rpt gen_tac >> strip_tac >>
    drule shim_tree >>
    disch_then (qspecl_then [`p`,`locs`,`dcs`,`cs`,`benv`] strip_assume_tac) >>
    first_assum (qspec_then `1w::q` mp_tac) >>
    first_x_assum (qspec_then `r0` mp_tac) >>
    simp[] >> rpt strip_tac >>
    first_x_assum (qspec_then `x::q` mp_tac) >> simp[] >> strip_tac >>
    gvs[follow_def, asked_def, journal_written_def, journal_read_def,
        fits_def])
  >- (
    rpt gen_tac >> strip_tac >>
    gvs[follow_def, asked_def, journal_written_def, journal_read_def,
        fits_def] >>
    PairCases_on `e` >> gvs[] >> Cases_on `a` >> gvs[])
QED
