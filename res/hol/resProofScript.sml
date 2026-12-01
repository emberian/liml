(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the theorems (design/LANGUAGE.md section 10 and 13), stated about the
  definitions of res/hol that run.  Specification only: nothing here is
  derived.  Each statement is followed by a proof script where one was
  attempted and by a plan where it was not; `cheat` marks every statement
  that has no proof.  None of this has been checked by HOL.

  The base theories are used at the widened types of PROTOCOL.md section 2
  (T-WIDE: vat ids are num list, records have any length).  Until that
  re-proof exists the names vatHost$host_tree, vatSys$painted, ... below
  mean the widened ones, and this file cannot build.
*)
Theory resProof
Ancestors
  mlstring integer resBase resSyntax resText resTextProof resCodec resExt resCheck resReflect
  resMachine resSnap resKernel resSim vatNode vatHost vatHostProg vatHostTree vatSys vatMarker
Libs
  preamble

(* ---- running a journal ---- *)

Definition run_state_def:
  run_state img J = FOLDL (λi r. FST (rturn i r)) img J
End

Definition run_outs_def:
  (run_outs img [] = []) ∧
  (run_outs img (r::J) = SND (rturn img r) ++ run_outs (FST (rturn img r)) J)
End

(* an image a journal can produce: the only images the theorems are about *)
Definition reachable_def:
  reachable img ⇔ ∃J. img = run_state rinit J
End

(* ================= T1: every program is a vat with the colour rule ================= *)

(* res_prog = host_prog res_decs «rturn» «rinit» «rboot», res_decs the translation of this
   directory (resProgScript.sml, queued).  An instance of host_prog_host_tree. *)
Theorem res_prog_host_tree:
  host_tree rturn rinit rboot (itree_semantics res_prog)
Proof
  (* resProgScript: vatHostLib.host_prog_thms on the translator's certificates *)
  cheat
QED

(* the colour rule is the last line of rturn *)
Theorem rturn_stamps:
  ∀img r img2 outs f.
    rturn img r = (img2, outs) ∧ MEM f outs ⇒ ∃d b. f = stamp img2.icol (d, b)
Proof
  rw[rturn_def, turn_def] >> gvs[AllCaseEqs(), MEM_MAP] >>
  rename1 `MEM y (REVERSE _)` >> PairCases_on `y` >> metis_tac[]
QED

Theorem rturn_colour:
  ∀img r. img.icol ≤ (FST (rturn img r)).icol ∧
          (∀sender i dest col rest.
             explode r = CHR 1 :: (enc_vid sender ++ enc_num i ++ enc_vid dest ++ enc_num col ++ rest) ∧
             ¬img.irep ⇒ col ≤ (FST (rturn img r)).icol)
Proof
  (* consume sets icol := MAX icol col; nothing else assigns icol: run, accept, start, advance,
     commit, send, ctl and meta_call each return an image with the same icol (one lemma each, by
     unfolding); the rebuild branch returns an image decoded from a snapshot or `turn` of one *)
  cheat
QED

Theorem res_painted:
  ∀k. 0 < k ⇒ painted k (itree_semantics res_prog)
Proof
  (* host_painted with cs = λimg. img.icol, from rturn_stamps and rturn_colour *)
  cheat
QED

(* T1(b): the sliced, chunked turn function is the segment-atomic machine.  The source
   machine `sstep` of LANGUAGE.md 6.3 is not written in HOL yet; this is the statement its
   definition must make true.  Slices: a journal with pokes inserted anywhere gives the state
   and the logical sends of the journal without them and an unbounded slice. *)
Definition turn_k_def:
  turn_k k img r =
    let img1 = consume (img with <| iout := []; iturn := img.iturn + 1 |>) (explode r) in
    let img2 = run k img1 in
    let img4 = hold_world img2 in
      ((img4 with iout := []), MAP (stamp img4.icol) (REVERSE img4.iout))
End

Theorem slices_invisible:
  ∀J img. reachable img ∧ quiesces img J ⇒
    ∃k P. pokes_only P ∧
          logical (run_outs img (interleave J P)) =
          logical (FLAT (MAPi (λi r. SND (turn_k k (run_state_k k img (TAKE i J)) r)) J))
Proof
  (* `run` is deterministic and a poke changes nothing but ipoked; induction on the number of
     slices.  quiesces, pokes_only, logical (frames up to stream numbering) are to be defined. *)
  cheat
QED

(* ================= T-HOLD: a branch is silent ================= *)

Theorem rturn_holds_world:
  ∀img r img2 outs f.
    rturn img r = (img2, outs) ∧ img2.ispec ∧ MEM f outs ⇒ frame_dest f ≠ []
Proof
  (* hold_world filters iout by NULL d when ispec; stamp (d, b) begins with enc_vid d, and
     dec_enc_vid.  The rebuild branch emits only a poke to itself. *)
  cheat
QED

Theorem enact_releases_in_order:
  ∀img slot. (ctl img «enact» vunit slot).iout =
             (reply (img with <| iout := REVERSE img.iheld ++ img.iout; iheld := []; ispec := F |>)
                    slot (VInt (n2i (LENGTH img.iheld)))).iout
Proof
  rw[ctl_def]
QED

(* ================= T2: type safety ================= *)

(* No strand of an image a journal can produce is ever in the state Wrong, whatever the
   records were: bytes that do not decode, values of the wrong type, code that does not check
   are refused by accept, ctl and meta_call before they reach a strand. *)
Definition no_wrong_def:
  no_wrong img ⇔
    (∀st m. MEM st img.irun ⇒ st.sctl ≠ CRaise (wrong m)) ∧
    (∀q pd m. MEM (q, pd) img.ipend ⇒ (pend_strand pd).sctl ≠ CRaise (wrong m))
End

Theorem res_safe:
  ∀J. no_wrong (run_state rinit J)
Proof
  (* The invariant image_ok is to be found; it must say: idecls check (check_prog = []); each
     object's members check under idecls (check_object); each field holds a value of its
     declared type; each strand and each pending strand is typed frame by frame, which needs
     the declarative typing relation Σ; Φ; Γ ⊢ e : τ of LANGUAGE.md section 3 and a proof that
     `infer` is sound for it (algorithm W's soundness, with interface width).  Preservation is
     then by cases on `step`.  KNOWN TO BE FALSE TODAY for two reasons the checker must close
     first: the bodies of `arm` items are not checked against the frame they are attached to
     (check_member returns the state unchanged on NArm), and Meta.fill checks nothing.  Both
     are listed in BUILD-QUEUE.md as work before this proof. *)
  cheat
QED

(* what arrives is typed where it lands, with no assumption about the sender *)
Theorem accept_typed:
  ∀img t sel arg slot f fc o ps is ms q a r.
    ALOOKUP img.ifacets f = SOME fc ∧ fc.fkd = KObj ∧ ALOOKUP img.iobjs fc.fobj = SOME o ∧
    find_class o.ocls img.idecls = SOME (ps, is, ms) ∧
    find_sig_any img.idecls is sel = SOME (q, a, r) ∧
    MEM (BCall f sel arg slot) (THE (ALOOKUP (accept img (Msg (VRef img.ivat f fc.fepoch t) sel arg slot)).iobjs
                                              fc.fobj)).obox ∧
    ¬MEM (BCall f sel arg slot) o.obox ⇒
    vcheck img.idecls a arg
Proof
  rw[accept_def, to_obj_def, arg_ok_def] >> gvs[AllCaseEqs(), box_add_def, set_obj_def] >> cheat
QED

(* ================= T3: capability safety ================= *)

Definition refs_frame_def:
  refs_frame f = refs_fs (frame_env f) ++
                 (case f of FList kd vs env es => refs_vs vs | _ => [])
End

Definition refs_strand_def:
  refs_strand st =
    refs_fs st.sflds ++ FLAT (MAP refs_frame st.sstk) ++
    (case st.sctl of CExp env e => refs_fs env | CVal v => refs_v v | CRaise v => refs_v v) ++
    (case st.sslot of SOME s => refs_v s | NONE => []) ++
    FLAT (MAP (λm. case m of Msg t sel a sl => refs_v t ++ refs_v a ++
                                                (case sl of SOME s => refs_v s | NONE => [])) st.souts)
End

(* every reference the image holds *)
Definition holds_def:
  holds img =
    set (FLAT (MAP (λ(n, o). refs_fs o.oflds) img.iobjs)) ∪
    set (FLAT (MAP refs_strand img.irun)) ∪
    set (FLAT (MAP (λ(q, pd). refs_strand (pend_strand pd)) img.ipend)) ∪
    {x | ∃n o b f sel a sl. MEM (n, o) img.iobjs ∧ MEM (BCall f sel a sl) o.obox ∧
                            (MEM x (refs_v a) ∨ sl = SOME x)}
End

(* the facets this vat made in a turn, and the first facets of the vats it named *)
Definition minted_def:
  minted img img2 =
    {VRef v f ep i | (v = img.ivat ∧ img.inext ≤ f ∧ f < img2.inext) ∨
                     (∃n. v = img.ivat ++ [n] ∧ img.inext ≤ n ∧ n < img2.inext)}
End

Definition arrived_def:
  arrived r = {x | ∃sender i frame vat m sel a sl.
                     explode r = CHR 1 :: (enc_vid sender ++ enc_num i ++ frame) ∧
                     MEM x (refs_v a) ∨ sl = SOME x}
End

(* (a) T-CONFINE: a vat addresses only what it held, was sent, or made *)
Theorem send_needs_hold:
  ∀img r img2 outs f vat fct ep sel a sl.
    reachable img ∧ rturn img r = (img2, outs) ∧ MEM f outs ∧
    frame_msg f = SOME (Msg (VRef vat fct ep «») sel a sl) ⇒
    (∃i. VRef vat fct ep i ∈ holds img ∪ arrived r ∪ minted img img2) ∨
    (vat = img2.ivat ∧ fct = 0 ∧ sel = «poke»)
Proof
  (* send is called from commit (souts of a strand: built by apply_node from values of the
     strand, so in refs_strand), from reply/refuse (a slot: in the strand, a BCall, or the
     message being accepted), and from fork_at (the fresh child).  There is no reference
     literal: lex/parse produce no VRef, enc_v (VAst e) holds none, and VRef is built only by
     new_obj, k_restrict, suspend, NSpawn, NSelf, obj_info, fork_at, revoker, dec_v.
     frame_msg (decode a whole one-part frame) is to be defined. *)
  cheat
QED

(* (b) only connectivity begets connectivity *)
Theorem only_connectivity:
  ∀img r x. reachable img ∧ x ∈ holds (FST (rturn img r)) ∧ x ∉ holds img ⇒
            x ∈ arrived r ∪ minted img (FST (rturn img r)) ∨
            (∃o. x = VRef img.ivat o 0 «Meta») (* handed out by Ctl.objects to a holder of the control facet *)
Proof
  cheat
QED

(* (d) revocation is final: nothing sets a live bit again, and numbers are not reissued *)
Theorem revoke_final:
  ∀img f fc J. reachable img ∧ ALOOKUP img.ifacets f = SOME fc ∧ ¬fc.flive ⇒
    ∃fc2. ALOOKUP (run_state img J).ifacets f = SOME fc2 ∧ ¬fc2.flive
Proof
  (* invariants of reachable images: every facet number is below inext; inext never falls
     (rturn_inext_mono); the only assignments to flive are F (kill_facet, revoke_l,
     kill_facets) and T in facet0, used only at numbers ≥ inext.  A live image ignores rebuild
     frames, so its table is never replaced. *)
  cheat
QED

Theorem revoke_reaches_descendants:
  ∀gone tbl n fc p pc.
    ALOOKUP tbl n = SOME fc ∧ fc.fparent = SOME p ∧ MEM p gone ∧ SORTED $< (MAP FST tbl) ⇒
    ∃fc2. ALOOKUP (revoke_l gone tbl) n = SOME fc2 ∧ ¬fc2.flive
Proof
  Induct_on `tbl` >> rw[revoke_l_def] >> PairCases_on `h` >> gvs[revoke_l_def] >> rw[] >> gvs[] >>
  cheat
QED

(* (e) code carries no authority: by definition of refs_v *)
Theorem code_holds_nothing:
  ∀e cls ds. refs_v (VAst e) = [] ∧ refs_v (VCode cls ds) = []
Proof
  rw[refs_v_def]
QED

Theorem rturn_inext_mono:
  ∀img r. ¬img.irep ∧ img.iborn ⇒ img.inext ≤ (FST (rturn img r)).inext
Proof
  cheat
QED

(* ================= T4: the upgrade obligation, for every resident ================= *)

(* (a) the check asks for code for exactly the cases old code cannot read *)
Theorem upgrade_owed_exact:
  ∀img n o items q st ty lbl tn targs env fa r c.
    ALOOKUP img.iobjs n = SOME o ∧ MEM (q, Waiting st ty lbl) img.ipend ∧ st.sobj = n ∧
    st.sstk = FCase env fa :: r ∧ ty = TyC tn targs ∧ MEM c (new_ctors tn items) ⇒
    ((∃s. MEM s (upgrade_errs img n o items) ∧ isSuffix c s) ⇔
     ¬covers c (fa ++ arms_for st.shand lbl items))
Proof
  cheat
QED

(* (b) T-UPGRADE, position freedom: an accepted upgrade that only adds (fields, constructors,
   arms) commutes with every record that does not carry a new-case reply *)
Theorem upgrade_conservative:
  ∀img n o items J.
    reachable img ∧ ALOOKUP img.iobjs n = SOME o ∧ upgrade_errs img n o items = [] ∧
    adds_only o items ∧ EVERY (λr. ¬new_case items r) J ⇒
    run_state (apply_upgrade img n o items) J =
      apply_upgrade (run_state img J) n (THE (ALOOKUP (run_state img J).iobjs n)) items ∧
    run_outs (apply_upgrade img n o items) J = run_outs img J
Proof
  (* old code names only old fields and old constructors (parametricity of `step` in the
     fields it does not read and the arms it does not reach); adds_only and new_case are to be
     defined: no member replaced; a record whose reply value contains a constructor of
     new_ctors *)
  cheat
QED

(* (d) a reply that arrived before the code that reads it is delivered to that code *)
Theorem upgrade_delivers_parked:
  ∀img n o items q st ty lbl v.
    ALOOKUP img.iobjs n = SOME o ∧ MEM (q, Parked st ty lbl v F) img.ipend ∧ st.sobj = n ∧
    upgrade_errs img n o items = [] ∧ vcheck (img.idecls ++ FILTER is_decl items) ty v ⇒
    ∃o2. ALOOKUP (apply_upgrade img n o items).iobjs n = SOME o2 ∧ MEM (BResume q v F) o2.obox
Proof
  rw[apply_upgrade_def] >> pairarg_tac >> gvs[] >> cheat
QED

(* ================= T5: spawn ================= *)

Theorem spawn_fresh:
  ∀img r img2 outs f c.
    reachable img ∧ ¬img.irep ∧ rturn img r = (img2, outs) ∧ MEM f outs ∧
    frame_dest f = c ∧ is_install f ⇒
    ∃n. c = img.ivat ++ [n] ∧ img.inext ≤ n ∧ n < img2.inext
Proof
  cheat
QED

(* a vat born by Install is the program installed, whatever overtook the Install *)
Theorem born_is_program:
  ∀cls ds args early.
    check_prog (kernel_decls ++ ds) = [] ⇒
    run_state rinit (early ++ [install_rec cls ds args]) =
    run_state (run_state rinit [install_rec cls ds args]) early
Proof
  (* accept holds every message for an unborn vat in ihold and ctl moves ihold to ilocal at
     Install; needs: no frame of `early` is an Install or a rebuild frame, and slices do not
     end between (state it with turn_k for k large, then slices_invisible) *)
  cheat
QED

(* ================= T7: a snapshot is the image ================= *)

Definition image_wf_def:
  image_wf img ⇔
    EVERY wf_syntax img.idecls ∧ (∀n o. MEM (n, o) img.iobjs ⇒ EVERY wf_syntax o.omems) ∧
    img.iout = []
End

Theorem image_codec:
  ∀img. reachable img ⇒ decode_image (encode_image img) = SOME img
Proof
  (* reachable images have iout = [] (rturn clears it) and hold only syntax the parser made
     or `splice`/`fill`/`patch` built from it; needs parse_pp_exp for every term in the image
     (declarations, members, frames, closures), dec_enc_num/vid/str, and
     dec_v (dfuel (enc_v v ++ r)) (enc_v v ++ r) = SOME (v, r) by induction on v.
     Open: splice and patch can build terms that are not in the image of the parser (an
     antiquoted integer becomes a literal: fine; an arm appended to an `if`: prints as a case).
     wf_syntax must be closed under them, or the codec must normalise. *)
  cheat
QED

Theorem snapshot_run:
  ∀J1 J2 img. img = run_state rinit J1 ⇒
    run_state (THE (decode_image (encode_image img))) J2 = run_state rinit (J1 ++ J2)
Proof
  rw[] >> imp_res_tac image_codec >> gvs[reachable_def, run_state_def, FOLDL_APPEND] >> cheat
QED

(* ================= Reflection: history, moments, forks (LANGUAGE.md section 13) ================= *)

(* the history in the image is the journal *)
Theorem hist_is_journal:
  ∀J. EVERY (λr. ctl_frame (explode r) = NONE) J ⇒ (run_state rinit J).ihist = REVERSE J
Proof
  (* rturn conses r onto ihist before `turn`; turn and everything under it leave ihist alone *)
  cheat
QED

(* the frames fork_at emits rebuild exactly the past image, as a branch under a new name *)
Theorem fork_is_the_past:
  ∀J n img child ctlv img1 frames.
    EVERY (λr. ctl_frame (explode r) = NONE) J ∧ img = run_state rinit J ∧ n ≤ LENGTH J ∧
    fork_at img n = (img1, ctlv) ∧ frames = MAP (stamp img1.icol) (REVERSE img1.iout) ∧
    child = img.ivat ++ [img.inext] ⇒
    run_state rinit (MAPi (λi f. rec_of img.ivat i f) frames) =
    go_live (FOLDL (λi r. FST (turn i r)) rinit (TAKE n J)) child img.ivat
Proof
  (* ctl_drain applies frame k when ictln = k; a replay frame is `turn` on the record; go is
     go_live.  With hist_is_journal: TAKE n (REVERSE img.ihist) = TAKE n J. *)
  cheat
QED

(* a fork is a branch: until it is enacted nothing it does reaches the world *)
Theorem fork_is_silent:
  ∀img new old J. ¬MEM_enact J ⇒
    EVERY (λf. frame_dest f ≠ []) (run_outs (go_live img new old) J)
Proof
  (* go_live sets ispec; rturn_holds_world; only ctl «enact» and «drop» clear ispec *)
  cheat
QED

(* the past cannot be rewritten: no selector removes or changes a record of the history *)
Theorem history_only_grows:
  ∀img r. ¬img.irep ⇒ isSuffix img.ihist (FST (rturn img r)).ihist
Proof
  cheat
QED
