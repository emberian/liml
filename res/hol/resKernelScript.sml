(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the runtime around the evaluator, and the turn function
  (design/LANGUAGE.md sections 6.2 to 7, design/PROTOCOL.md sections 3 to 8).

    rturn : image -> mlstring -> image # mlstring list

  is the function host_prog hosts.  Everything a program cannot leave out is
  here and nowhere else: segments are atomic (commit / abort), sends go only
  through `send`, a value reaches a strand only through `accept` (typed),
  facets are checked on every delivery, world-bound frames are held in a
  branch (hold_world), every frame carries the image's colour (stamp), and a
  turn does at most `slice` transitions (run).
*)
Theory resKernel
Ancestors
  mlstring integer resBase resSyntax resText resCodec resExt resCheck resMachine resSnap
Libs
  preamble

(* ---- sending ---- *)

Definition out_frame_def:
  out_frame img dest body = (img with iout := (dest, body) :: img.iout)
End

Definition emit_parts_def:
  (emit_parts img vat (s:num) (i:num) (n:num) [] = img) ∧
  (emit_parts img vat s i n (c::cs) =
     emit_parts (out_frame img vat (implode (enc_num s ++ enc_num i ++ enc_num n ++ c)))
                vat s (i + 1) n cs)
End

(* a message to another vat: the next stream number to it, cut into frames *)
Definition emit_remote_def:
  emit_remote img vat payload =
    let s = (case ALOOKUP img.isend vat of SOME x => x | NONE => 0) in
    let cs = chunks (LENGTH payload) frame_max payload in
      emit_parts (img with isend := aupd vat (s + 1) img.isend) vat s 0 (LENGTH cs) cs
End

(* ---- branches (LANGUAGE.md section 13.5) ---- *)

(* A branch is a vat forked from another (ialias, its origin), alone or joined with the forks
   of other vats (ipeers).  It stays a branch for ever. *)
Definition is_branch_def:
  is_branch img ⇔ ¬NULL img.ialias
End

(* What a vat id means inside a branch: the origin of this vat is this vat, and the origin of
   a peer is the peer.  This is the re-pointing of references between the vats of a branch;
   values keep the ids they had. *)
Definition repoint_def:
  repoint img vat =
    if ¬is_branch img then vat
    else if vat = img.ialias then img.ivat
    else (case ALOOKUP img.ipeers vat of SOME w => w | NONE => vat)
End

Definition in_branch_def:
  in_branch img vat ⇔ vat = img.ivat ∨ MEM vat (MAP SND img.ipeers)
End

(* a value that leaves a branch names the branch.s vats, not the vats they were forked from *)
Definition export_v_def:
  (export_v img (VInt i) = VInt i) ∧
  (export_v img (VStr s) = VStr s) ∧
  (export_v img (VCon c vs) = VCon c (export_vs img vs)) ∧
  (export_v img (VTup vs) = VTup (export_vs img vs)) ∧
  (export_v img (VRec fs) = VRec (export_fs img fs)) ∧
  (export_v img (VClo env p b) = VClo env p b) ∧
  (export_v img (VFn f vs) = VFn f vs) ∧
  (export_v img (VRef vat f ep ifc) = VRef (repoint img vat) f ep ifc) ∧
  (export_v img (VSel i m) = VSel i m) ∧
  (export_v img (VAst e) = VAst e) ∧
  (export_v img (VCode cls ds) = VCode cls ds) ∧
  (export_vs img [] = []) ∧
  (export_vs img (v::vs) = export_v img v :: export_vs img vs) ∧
  (export_fs img [] = []) ∧
  (export_fs img ((n, v)::fs) = (n, export_v img v) :: export_fs img fs)
End

Definition export_slot_def:
  export_slot img slot = case slot of NONE => NONE | SOME s => SOME (export_v img s)
End

(* What a device command does to the world, as the machine classes it (design/MACHINE.md
   section 13): the store's writes, the parameter memory, the network, the serial line, the
   infrared port and the logs are EFFECTS.  The screen, the clock and the sound are the vat's
   own view, and a question is asked for real: a branch has those of its own. *)
Definition world_effect_def:
  world_effect (p:num) (op:num) ⇔
    (p = 5 ∧ (op = 1 ∨ op = 2 ∨ op = 5)) ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10
End

Definition first_op_def:
  first_op b = if strlen b = 0 then 0 else ORD (strsub b 0)
End

(* The only way a message leaves a strand or the kernel.

   In a branch: a message to a vat of the branch is sent to it; the answer to a question that
   was put to the branch from outside goes back to whoever asked; everything else, to the world
   or to a vat outside the branch, is an effect and is HELD at the gate (iheld), as the message
   it is.  Nothing held leaves except through `enact`, by way of the origin vat (kern «admit»). *)
Definition send_def:
  send img m =
    case m of
      Msg t sel arg slot =>
        (case t of
           VRef vat0 f ep ifc =>
             (let vat = repoint img vat0 in
                if vat = img.ivat then (img with ilocal := img.ilocal ++ [m])
                else if is_branch img ∧ NULL vat ∧
                        (case arg of VStr b => ¬world_effect f (first_op b) | _ => F) then
                  (* the branch's own screen, clock and sound, and its questions *)
                  (case arg of
                     VStr b => out_frame img [] (implode (CHR (f MOD 256) :: explode b))
                   | _ => img)
                else if is_branch img then
                  (if in_branch img vat then emit_remote img vat (enc_msg f ep sel arg slot)
                   else if (sel = «resolve» ∨ sel = «refuse») ∧ MEM t img.iopen then
                     emit_remote (img with iopen := FILTER (λs. s ≠ t) img.iopen) vat
                                 (enc_msg f ep sel (export_v img arg) NONE)
                   else
                     (img with iheld := img.iheld ++
                        [(vat, implode (enc_msg f ep sel (export_v img arg) (export_slot img slot)))]))
                else if NULL vat then
                  (* a device of the outside world: port f, the bytes of the command *)
                  (case arg of
                     VStr b => out_frame img [] (implode (CHR (f MOD 256) :: explode b))
                   | _ => img)
                else emit_remote img vat (enc_msg f ep sel arg slot))
         | _ => img)
End

(* a message of the kernel to the kernel of another vat: to its door, facet 1, which no value
   names.  Not an effect: it carries the bookkeeping of forks, and is never held. *)
Definition kern_send_def:
  kern_send img vat sel arg slot = emit_remote img vat (enc_msg 1 0 sel arg slot)
End

Definition refuse_def:
  refuse img slot r = case slot of NONE => img | SOME s => send img (Msg s «refuse» r NONE)
End

Definition reply_def:
  reply img slot v = case slot of NONE => img | SOME s => send img (Msg s «resolve» v NONE)
End

Definition dead_def:
  dead = VCon «Dead» []
End

(* ---- objects, strands, segments ---- *)

Definition strand0_def:
  strand0 (n:num) =
    <| sobj := n; sctl := CVal vunit; sstk := []; sslot := NONE; sflds := []; souts := [];
       shand := «»; stag := (0:int); slbl := 0 |>
End

Definition set_obj_def:
  set_obj (n:num) o img = (img with iobjs := aupd n o img.iobjs)
End

Definition box_add_def:
  box_add img (n:num) b =
    case ALOOKUP img.iobjs n of
      NONE => img
    | SOME o => set_obj n (o with obox := o.obox ++ [b]) img
End

(* a segment ends: its fields become the object's, its sends are released, in order *)
Definition commit_def:
  commit img st =
    let img1 = (case ALOOKUP img.iobjs st.sobj of
                  NONE => img
                | SOME o => set_obj st.sobj (o with <| oflds := st.sflds; obusy := F |>) img) in
      FOLDL send img1 (REVERSE st.souts)
End

(* a segment raised: nothing it did is kept *)
Definition abort_def:
  abort img st =
    case ALOOKUP img.iobjs st.sobj of
      NONE => img
    | SOME o => set_obj st.sobj (o with obusy := F) img
End

(* ---- the end of an object ---- *)

Definition sever_slots_def:
  (sever_slots img (n:num) [] = (img, [])) ∧
  (sever_slots img n ((q, pd)::r) =
     if (pend_strand pd).sobj = n then
       sever_slots (refuse img (pend_strand pd).sslot (VCon «Severed» [])) n r
     else (let (img1, ps) = sever_slots img n r in (img1, (q, pd) :: ps)))
End

Definition refuse_box_def:
  (refuse_box img [] = img) ∧
  (refuse_box img (b::r) =
     case b of
       BCall f sel arg slot => refuse_box (refuse img slot dead) r
     | _ => refuse_box img r)
End

(* the facets of a dead object are revoked: gone, not merely used *)
Definition kill_facets_def:
  (kill_facets (n:num) [] = []) ∧
  (kill_facets n ((k, fc)::r) =
     (k, (if fc.fobj = n ∧ fc.fkd ≠ KCtl ∧ fc.fkd ≠ KKern then (fc with <| flive := F; fgone := T |>)
          else fc)) :: kill_facets n r)
End

Definition kill_obj_def:
  kill_obj img (n:num) =
    case ALOOKUP img.iobjs n of
      NONE => img
    | SOME o =>
        (let (img1, ps) = sever_slots img n img.ipend in
         let img2 = refuse_box img1 o.obox in
         let o1 = (o with <| olive := F; obox := []; obusy := F |>) in
           ((set_obj n o1 img2) with <| ipend := ps; ifacets := kill_facets n img2.ifacets |>))
End

Definition launch_def:
  launch img (n:num) o st =
    ((set_obj n (o with obusy := T) img) with irun := img.irun ++ [st])
End

(* at an ask: a fresh request number, a one-shot facet for the reply, the strand stored as data *)
Definition suspend_def:
  suspend img st t m a =
    case t of
      VRef vat f ep ifc =>
        (let q = img.inext in
         let slot = VRef img.ivat q 0 «Resolver» in
         let ty = (if m = «restrict» then
                     (* what the checker gave the node (NRestrict), whoever answers *)
                     (case a of
                        VTup [VStr j; ns; g] => TyRec [(«it», TyRef j); («revoke», TyRef «Revoker»)]
                      | _ => TyC «value» [])
                   else
                     (case find_sig img.idecls ifc m of
                        SOME (qq, ta1, tr) => tr
                      | NONE => TyC «value» [])) in
         let fc = ((facet0 st.sobj (KSlot q) «Resolver») with fonce := T) in
         let kept = (st with <| souts := []; sctl := CVal vunit |>) in
         let img1 = (img with <| inext := q + 1;
                                 ifacets := img.ifacets ++ [(q, fc)];
                                 ipend := img.ipend ++ [(q, Waiting kept ty st.slbl)] |>) in
           commit img1 (st with souts := Msg t m a (SOME slot) :: st.souts))
    | _ => (img with irun := (st with sctl := CRaise (wrong «ask of something that is not a reference»)) :: img.irun)
End

Definition park_def:
  park img st pd =
    let q = img.inext in
      commit (img with <| inext := q + 1; ipend := img.ipend ++ [(q, pd)] |>) st
End

Definition fault_def:
  fault img s = (img with ifaults := TAKE 8 (s :: img.ifaults))
End

(* A segment that raised: nothing it did is kept.  The segment that runs the state
   initialisers of an object (handler «#init») must end: an object whose initialisers raise,
   or wait, never has its fields, and is dead. *)
Definition fail_seg_def:
  fail_seg img st v =
    let img1 = (case st.sslot of
                  NONE => fault (abort img st) (concat [st.shand; «: »; show_v v])
                | SOME s => refuse (abort img st) (SOME s) (VCon «Raised» [VStr (show_v v)])) in
      if st.shand = «#init» then kill_obj img1 st.sobj else img1
End

Definition init_waits_def:
  init_waits = VCon «Fail» [VStr «a state initialiser cannot wait»]
End

(* one transition of the strand at the head, and what follows from how it ended *)
Definition advance_def:
  advance img st =
    case step img st of
      (img1, st1, stt) =>
        (case stt of
           SRun => (img1 with irun := st1 :: img1.irun)
         | SDone v => reply (commit img1 st1) st1.sslot v
         | SFail v => fail_seg img1 st1 v
         | SAsk t m a =>
             if st1.shand = «#init» then fail_seg img1 st1 init_waits else suspend img1 st1 t m a
         | SHole h =>
             if st1.shand = «#init» then fail_seg img1 st1 init_waits
             else park img1 st1 (AtHole (st1 with souts := []) h)
         | SNoArm v =>
             if st1.shand = «#init» then fail_seg img1 st1 init_waits
             else park img1 st1 (NoArm (st1 with souts := []) v))
End

(* ---- facets ---- *)

Definition kill_facet_def:
  kill_facet img (f:num) =
    case ALOOKUP img.ifacets f of
      NONE => img
    | SOME fc => (img with ifacets := aupd f (fc with flive := F) img.ifacets)
End

(* The inherited facet a use of facet f in a branch counts against: f itself if the branch
   was born with it, else the nearest ancestor it was born with (a facet made in the branch by
   `restrict` carries its parent.s authority), else none (a facet of an object made in the
   branch has no counterpart in the present). *)
Definition use_of_def:
  (use_of 0 tbl (floor:num) (f:num) = NONE) ∧
  (use_of (SUC k) tbl floor f =
     case ALOOKUP tbl f of
       NONE => NONE
     | SOME fc =>
         if f < floor then SOME (f, fc.fepoch)
         else (case fc.fparent of NONE => NONE | SOME p => use_of k tbl floor p))
End

(* every message a branch accepts is recorded against the facet it came through *)
Definition note_use_def:
  note_use img (f:num) fc =
    if ¬is_branch img ∨ fc.fkd = KCtl ∨ fc.fkd = KKern then img
    else
      (case use_of (LENGTH img.ifacets + 1) img.ifacets img.ifloor f of
         NONE => img
       | SOME u => if MEM u img.iused then img else (img with iused := u :: img.iused))
End

(* is the use (facet, epoch) still good in this image: the facet exists, has not been revoked,
   and has not been rebound since *)
Definition use_ok_def:
  use_ok img u =
    case u of
      VTup [VInt f; VInt ep] =>
        (case ALOOKUP img.ifacets (i2n f) of
           SOME fc => ¬fc.fgone ∧ fc.fepoch = i2n ep
         | NONE => F)
    | _ => F
End

(* revoke: the facets in `gone` and every facet descended from one.  A child's
   number is larger than its parent's and the table is in order of number, so
   one pass finds all descendants. *)
Definition revoke_l_def:
  (revoke_l gone [] = []) ∧
  (revoke_l gone ((n, fc)::r) =
     if MEM n gone ∨ (case fc.fparent of SOME p => MEM p gone | NONE => F) then
       (n, (fc with <| flive := F; fgone := T |>)) :: revoke_l (n::gone) r
     else (n, fc) :: revoke_l gone r)
End

Definition revoker_def:
  revoker img (tgt:num) sel arg slot =
    if sel = «revoke» then reply (img with ifacets := revoke_l [tgt] img.ifacets) slot vunit
    else if sel = «rebind» then
      (case arg of
         VRef vat g ep ifc =>
           if vat = img.ivat then
             (case (ALOOKUP img.ifacets tgt, ALOOKUP img.ifacets g) of
                (SOME ft, SOME fg) =>
                  (let ft1 = (ft with <| fobj := fg.fobj; fepoch := ft.fepoch + 1 |>) in
                     reply (img with ifacets := aupd tgt ft1 img.ifacets) slot
                           (VRef img.ivat tgt (ft.fepoch + 1) ft.fiface))
              | _ => refuse img slot dead)
           else refuse img slot (VCon «BadArg» [])
       | _ => refuse img slot (VCon «BadArg» []))
    else refuse img slot (VCon «NotUnderstood» [])
End

(* a reply reaches its request: typed, or parked, or dropped with the slot left open *)
Definition resolve_req_def:
  resolve_req img (f:num) (q:num) sel arg =
    case ALOOKUP img.ipend q of
      SOME (Waiting st ty lbl) =>
        if sel = «refuse» then
          (* the reason is typed like any value that arrives *)
          box_add (kill_facet img f) st.sobj
                  (BResume q (VCon «Refused» [if vcheck img.idecls (TyC «reason» []) arg then arg
                                              else dead]) T)
        else if vcheck img.idecls ty arg then
          box_add (kill_facet img f) st.sobj (BResume q arg F)
        else if parkable img.idecls ty arg then
          ((kill_facet img f) with ipend := aupd q (Parked st ty lbl arg F) img.ipend)
        else img
    | _ => img
End

(* ---- history, forks and the tables, as values (LANGUAGE.md section 13) ---- *)

(* a frame that is not part of a message: parts = 0.  Only a vat being rebuilt reads them. *)
Definition raw_frames_def:
  (raw_frames img vat (s:num) [] = img) ∧
  (raw_frames img vat s (p::ps) =
     raw_frames (out_frame img vat (implode (enc_num s ++ enc_num 0 ++ enc_num 0 ++ p))) vat (s + 1) ps)
End

(* a fork of this vat as it was after its first n records: a fresh vat id is sent the snapshot the
   history starts from, the first n records, and `go`.  The fork is born a branch: what it would
   send out of itself is held.  It keeps what the rebuilt history sent other vats (ispool) until
   it is joined with forks of them, or enacts or drops alone.  The reply is the fork's control
   reference. *)
Definition fork_at_def:
  fork_at img (n:num) =
    let child = img.ivat ++ [img.inext] in
    let base = (if img.ibase = «» then [] else [CHR 5 :: explode img.ibase]) in
    let recs = MAP (λr. CHR 3 :: explode r) (TAKE n (REVERSE img.ihist)) in
    let go = [CHR 4 :: (enc_vid child ++ enc_vid img.ivat)] in
      (raw_frames (img with inext := img.inext + 1) child 0 (base ++ recs ++ go),
       VRef child 0 0 «Ctl»)
End

(* ---- cuts by colour (vatMarker: the cut of colour k is each vat before its first record of
   colour k or more) ---- *)

(* the colour a record carries *)
Definition rec_col_def:
  rec_col cs =
    case cs of
      [] => 0
    | (c::r1) =>
        if ORD c ≠ 1 then 0
        else
          (case dec_vid r1 of
             NONE => 0
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => 0
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => 0
                     | SOME (dest, r4) =>
                         (case dec_num r4 of
                            NONE => 0
                          | SOME (col, r5) => col))))
End

(* how many records, oldest first, come before the first of colour k or more *)
Definition cut_len_def:
  (cut_len (k:num) [] = 0) ∧
  (cut_len k (r::rs) = if rec_col (explode r) < k then 1 + cut_len k rs else 0)
End

(* ---- the link: whole messages, in the order each sender sent them ---- *)

Definition have_all_def:
  (have_all 0 ps ⇔ T) ∧
  (have_all (SUC k) ps ⇔ IS_SOME (ALOOKUP ps k) ∧ have_all k ps)
End

Definition join_parts_def:
  (join_parts 0 ps = []) ∧
  (join_parts (SUC k) ps =
     join_parts k ps ++ [case ALOOKUP ps k of SOME s => s | NONE => «»])
End

Definition release_def:
  (release 0 img sender acc = (img, REVERSE acc)) ∧
  (release (SUC k) img sender acc =
     let s = (case ALOOKUP img.irecv sender of SOME x => x | NONE => 0) in
       (case ALOOKUP img.iwhole (sender, s) of
          NONE => (img, REVERSE acc)
        | SOME w =>
            release k (img with <| iwhole := adel (sender, s) img.iwhole;
                                   irecv := aupd sender (s + 1) img.irecv |>) sender (w :: acc)))
End

(* A frame of a message that was already delivered is ignored.  The transport delivers each
   frame once, so this happens only when a branch is joined: a peer sends again everything its
   past had sent, and what this vat's past had consumed is dropped here. *)
Definition link_in_def:
  link_in img sender (stream:num) (part:num) (parts:num) payload =
    if stream < (case ALOOKUP img.irecv sender of SOME x => x | NONE => 0) then (img, [])
    else
      (let key = (sender, stream) in
       let ps = (part, payload) :: (case ALOOKUP img.iparts key of SOME x => x | NONE => []) in
         if have_all parts ps then
           (let img1 = (img with <| iparts := adel key img.iparts;
                                    iwhole := (key, concat (join_parts parts ps)) :: img.iwhole |>) in
              release (LENGTH img1.iwhole + 1) img1 sender [])
         else ((img with iparts := aupd key ps img.iparts), []))
End

(* a whole message from another vat.  In a branch, a question from outside the branch is
   noted: its answer is the one thing a branch sends out without `enact`. *)
Definition deliver_def:
  deliver dest img w =
    case dec_msg dest (explode w) of
      SOME m =>
        (let img1 = (img with ilocal := img.ilocal ++ [m]) in
           (case m of
              Msg t sel arg slot =>
                (case slot of
                   SOME (VRef v f ep i) =>
                     if is_branch img ∧ ¬in_branch img (repoint img v) then
                       (img1 with iopen := VRef v f ep i :: img.iopen)
                     else img1
                 | _ => img1)))
    | NONE => img
End

(* ---- joining forks into one branch ---- *)

Definition join_pairs_def:
  (join_pairs [] = SOME []) ∧
  (join_pairs (v::vs) =
     case v of
       VTup [VRef o1 f1 e1 i1; VRef o2 f2 e2 i2] =>
         (* each is the control facet of a vat: holding it is authority over all of that vat *)
         if f1 = 0 ∧ f2 = 0 then
           (case join_pairs vs of NONE => NONE | SOME r => SOME ((o1, o2) :: r))
         else NONE
     | _ => NONE)
End

Definition seen_from_def:
  seen_from tbl (v : num list) = case ALOOKUP tbl v of SOME (n:num) => n | NONE => 0
End

(* Joining is by a notice from each side (a frame of kind 7, read by the kernel, never by a
   program).  `join` records the peers this fork is to have (iwant) and tells each how many
   messages this side's past had sent its origin.  A peer becomes a vat of the branch here
   (ipeers) when ITS notice arrives, which it sends once it has joined; so nothing is sent to
   a fork that does not yet know the sender.

   greet: the peer w, a fork of o, has joined, and its past had sent this vat's origin `sent`
   messages.
   - If this vat's past had received more than that, the two pasts are not one moment of the
     system (vatCut.cut_inconsistent): the branch is broken and will never enact.
   - The link to w continues the link the origins had.
   - Everything the rebuilt history had sent o is sent to w again.  link_in at w drops what
     w's past had consumed, so what w receives is exactly the messages in flight across the cut.
   - What this fork has held for o since it went live is sent to w. *)
Definition greet_def:
  greet img o w (sent:num) =
    let img1 = (img with <| ipeers := img.ipeers ++ [(o, w)];
                            iwant := FILTER (λ(o1, w1). w1 ≠ w) img.iwant;
                            isend := aupd w (seen_from img.ipsend o) img.isend;
                            irecv := aupd w (seen_from img.iprecv o) img.irecv;
                            ispool := FILTER (λ(d, b). d ≠ o) img.ispool;
                            iheld := FILTER (λ(d, b). d ≠ o) img.iheld |>) in
    let img2 = (if sent < seen_from img.iprecv o then
                  fault (img1 with ibroken := T)
                        (concat [«inconsistent cut: this vat had received »;
                                 num_to_str (seen_from img.iprecv o); « messages from »; show_vid o;
                                 «, which had sent it »; num_to_str sent])
                else img1) in
    let img3 = FOLDL (λi (d, b). if d = o then out_frame i w b else i) img2 (REVERSE img.ispool) in
      FOLDL (λi (d, b). if d = o then emit_remote i w (explode b) else i) img3 img.iheld
End

(* the notices that came before this fork was told whom to join *)
Definition greet_all_def:
  (greet_all img [] = img) ∧
  (greet_all img ((w, sent)::r) =
     greet_all
       (case FILTER (λ(o1, w1). w1 = w) img.iwant of
          ((o, w2)::x) => greet (img with inotes := FILTER (λ(w3, s3). w3 ≠ w) img.inotes) o w sent
        | [] => img)
       r)
End

Definition join_branch_def:
  join_branch img ps =
    let img1 = FOLDL (λi (o, w).
                        out_frame i w (implode (enc_num (seen_from img.ipsend o) ++ enc_num 0 ++
                                                enc_num 0 ++ [CHR 7])))
                     (img with iwant := ps) ps in
      greet_all img1 img1.inotes
End

Definition notice_def:
  notice img sender (sent:num) payload =
    case payload of
      [] => img
    | (k::r) =>
        if ORD k ≠ 7 ∨ ¬is_branch img then img
        else greet_all (img with inotes := img.inotes ++ [(sender, sent)]) [(sender, sent)]
End

(* ---- the gate: effects of a branch leave through its origin (LANGUAGE.md 13.5) ---- *)

Definition door_def:
  door (v : num list) = VRef v 1 0 «»
End

Definition release_eff_def:
  release_eff img e =
    case e of
      VTup [VStr d; VStr b] =>
        (case dec_vid (explode d) of
           SOME (dest, r) =>
             (case dec_msg dest (explode b) of
                SOME m => send img m
              | NONE => img)
         | NONE => img)
    | _ => img
End

Definition stale_def:
  stale = VCon «Raised» [VStr «enact refused: the branch used authority that has since been revoked»]
End

(* The kernel's door.  Messages come only from other kernels: no value names facet 1.

   «admit» (uses, effects): a fork of this vat asks that the effects it held leave.  They leave
     from here, now, if every facet the fork was used through is, in THIS vat's table at THIS
     moment, not revoked and at the same epoch.  The check and the release are one turn.  If
     this vat is itself a branch the effects are held again, by `send`.
   «check» (uses, (doors, home, home uses, effects)): the same test for one vat of a branch
     of several; if it passes, the question goes on to the next vat of the branch, and at the
     end to the origin of the vat whose effects they are.
   «vouch» (...): at a fork: put the test to this fork's origin, with this fork's uses. *)
Definition kern_def:
  kern img sel arg slot =
    if sel = «admit» then
      (case arg of
         VTup [uses; effs] =>
           if EVERY (use_ok img) (list_of_v uses) then
             reply (FOLDL release_eff img (list_of_v effs)) slot (VInt (n2i (LENGTH (list_of_v effs))))
           else refuse (fault img «enact refused: a fork used a facet revoked or rebound since») slot stale
       | _ => img)
    else if sel = «check» then
      (case arg of
         VTup [uses; VTup [doors; VRef home f1 e1 i1; huses; effs]] =>
           if EVERY (use_ok img) (list_of_v uses) then
             (case list_of_v doors of
                [] => kern_send img home «admit» (VTup [huses; effs]) slot
              | (d::ds) =>
                  (case d of
                     VRef p f2 e2 i2 =>
                       kern_send img p «vouch» (VTup [vlist ds; VRef home f1 e1 i1; huses; effs]) slot
                   | _ => img))
           else refuse (fault img «enact refused: a fork used a facet revoked or rebound since») slot stale
       | _ => img)
    else if sel = «vouch» then
      (if ¬is_branch img then img
       else if img.ibroken then
         refuse img slot (VCon «Raised» [VStr «enact refused: the cut of this branch is not consistent»])
       else
         kern_send img img.ialias «check»
           (VTup [vlist (MAP (λ(f, ep). VTup [VInt (n2i f); VInt (n2i ep)]) img.iused); arg]) slot)
    else img
End

Definition obj_info_def:
  obj_info img (n, o) =
    VRec [(«class», VStr o.ocls); («id», VInt (n2i n));
          («it», VRef img.ivat o.oface 0
                   (case ALOOKUP img.ifacets o.oface of SOME fc => fc.fiface | NONE => «Any»));
          («live», vbool o.olive); («meta», VRef img.ivat (o.oface + 1) 0 «Meta»)]
End

Definition fk_name_def:
  fk_name k =
    case k of
      KObj => «object»
    | KMeta => «meta»
    | KSlot q => «reply slot»
    | KRev t => strcat «revoker of » (num_to_str t)
    | KCtl => «control»
    | KKern => «kernel»
End

Definition facet_info_def:
  facet_info (n, fc) =
    VRec [(«epoch», VInt (n2i fc.fepoch)); («id», VInt (n2i n)); («iface», VStr fc.fiface);
          («kind», VStr (fk_name fc.fkd)); («live», vbool fc.flive); («obj», VInt (n2i fc.fobj));
          («tag», VInt fc.ftag)]
End

Definition arg_ok_def:
  arg_ok img o sel arg ⇔
    case find_class o.ocls img.idecls of
      NONE => T
    | SOME (ps, is, ms) =>
        (case find_sig_any img.idecls is sel of
           SOME (q, a, r) => vcheck img.idecls a arg
         | NONE =>
             (case sig_in sel scriptable of
                SOME (q, a, r) => vcheck img.idecls a arg
              | NONE => T))
End

(* ---- the invariant of type safety, as a function (resSpecScript.sml: image_ok) ---- *)

(* a strand that is running is typed from its control, like one parked at a hole *)
Definition run_as_pend_def:
  run_as_pend sd = ((0:num), AtHole sd «»)
End

Definition obj_errs_def:
  obj_errs img funs (n, o) =
    if ¬o.olive then []
    else
      (case find_class o.ocls img.idecls of
         NONE => [concat [«object »; num_to_str n; «: no class»]]
       | SOME (ps, is, ms0) =>
           (let runs = FILTER (λsd. sd.sobj = n) img.irun in
            let st1 = live_obj img.idecls funs n o.ocls ps is o.omems
                               (o.oflds ++ FLAT (MAP (λsd. sd.sflds) runs))
                               (MAP run_as_pend runs ++ img.ipend) cst0 in
            let bad = FILTER (λb. case b of
                                    BCall f sel arg slot =>
                                      (case ALOOKUP img.ifacets f of
                                         SOME fc => fc.fkd = KObj ∧ ¬arg_ok img o sel arg
                                       | NONE => F)
                                  | _ => F) o.obox in
              MAP (λe. concat [«object »; num_to_str n; «: »; e])
                  (REVERSE st1.cerrs ++
                   (if NULL bad then [] else [«a request in its mailbox is not typed»]))))
End

(* What is not typed in an image: its declarations, and every live object as it stands, with
   its fields, its mailbox and its strands, running and suspended.  [] is the invariant
   res_safe preserves; `Ctl.sound` returns this list, so a running system can be asked. *)
Definition image_errs_def:
  image_errs img =
    let (funs, st0) = check_items img.idecls [] img.idecls cst0 in
      REVERSE st0.cerrs ++ FLAT (MAP (obj_errs img funs) img.iobjs)
End

(* ---- the vat's control facet ---- *)

Definition ctl_def:
  ctl img sel arg slot =
    if sel = «install» then
      (if img.iborn then refuse img slot (VCon «NotAllowed» [])
       else
         (case arg of
            VTup [VCode cls ds; VTup args] =>
              (let all = kernel_decls ++ ds in
               let errs = check_prog all in
                 if ¬NULL errs then
                   refuse (fault img (strcat «install: » (str_join «; » errs))) slot
                          (VCon «Raised» [VStr (str_join «; » errs)])
                 else
                   (case find_class cls all of
                      NONE => refuse img slot (VCon «BadArg» [])
                    | SOME (ps, is, ms) =>
                        if ¬vcheck_l all (MAP SND ps) args then refuse img slot (VCon «BadArg» [])
                        else
                          (case new_obj (img with idecls := all) cls args of
                             NONE => refuse img slot (VCon «BadArg» [])
                           | SOME (img1, v) =>
                               reply (img1 with <| iborn := T; ilocal := img1.ilocal ++ img1.ihold;
                                                   ihold := [] |>) slot vunit)))
          | _ => refuse img slot (VCon «BadArg» [])))
    else if sel = «poke» then (img with ipoked := F)
    else if sel = «mark» then img
    else if sel = «speculate» then reply (img with ispec := T) slot vunit
    else if sel = «enact» then
      (if is_branch img then
         (* nothing leaves from here: the held effects, and the facets this branch has been
            used through, go to the origin (and, in a branch of several, round every vat of
            it first), which answers the request *)
         (if img.ibroken then
            refuse img slot (VCon «Raised» [VStr «enact refused: the cut of this branch is not consistent»])
          else if ¬NULL img.iwant then
            refuse img slot (VCon «Raised» [VStr «enact refused: a vat of this branch has not joined»])
          else
            (let uses = vlist (MAP (λ(f, ep). VTup [VInt (n2i f); VInt (n2i ep)]) img.iused) in
             let effs = vlist (MAP (λ(d, b). VTup [VStr (implode (enc_vid d)); VStr b]) img.iheld) in
             let img1 = (img with <| iheld := []; ispool := []; isolo := NULL img.ipeers;
                                     iopen := (case slot of
                                                 NONE => img.iopen
                                               | SOME s => FILTER (λx. x ≠ s) img.iopen) |>) in
               (case MAP SND img.ipeers of
                  [] => kern_send img1 img.ialias «admit» (VTup [uses; effs]) slot
                | (p::ps) =>
                    kern_send img1 p «vouch»
                      (VTup [vlist (MAP door ps); door img.ialias; uses; effs]) slot)))
       else
         reply (FOLDL (λi (d, b). if NULL d then out_frame i d b else emit_remote i d (explode b))
                      (img with <| iheld := []; ispec := F |>) img.iheld)
               slot (VInt (n2i (LENGTH img.iheld))))
    else if sel = «drop» then
      reply (img with <| iheld := []; ispec := is_branch img; ispool := [];
                         isolo := (is_branch img ∧ NULL img.ipeers) |>)
            slot (VInt (n2i (LENGTH img.iheld)))
    else if sel = «cut» then
      (case arg of
         VInt k => reply img slot (VInt (n2i (cut_len (i2n k) (REVERSE img.ihist))))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «fork_cut» then
      (case arg of
         VInt k =>
           (let (img1, v) = fork_at img (cut_len (i2n k) (REVERSE img.ihist)) in reply img1 slot v)
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «join» then
      (* once: and not after it has enacted or dropped alone (what was in flight is gone) *)
      (if ¬is_branch img ∨ img.isolo ∨ ¬NULL img.ipeers ∨ ¬NULL img.iwant then
         refuse img slot (VCon «NotAllowed» [])
       else
         (case join_pairs (list_of_v arg) of
            NONE => refuse img slot (VCon «BadArg» [])
          | SOME ps =>
              reply (join_branch img (FILTER (λ(o, w). o ≠ img.ialias ∧ w ≠ img.ivat) ps)) slot vunit))
    else if sel = «sound» then reply img slot (vlist (MAP VStr (image_errs img)))
    else if sel = «used» then
      reply img slot (vlist (MAP (λ(f, ep). VTup [VInt (n2i f); VInt (n2i ep)]) img.iused))
    else if sel = «branch» then
      reply img slot
        (VRec [(«broken», vbool img.ibroken); («fork», vbool (is_branch img));
               («held», VInt (n2i (LENGTH img.iheld))); («peers», VInt (n2i (LENGTH img.ipeers)))])
    else if sel = «snapshot» then reply img slot (VStr (encode_image img))
    else if sel = «faults» then reply img slot (vlist (MAP VStr img.ifaults))
    else if sel = «history» then reply img slot (VInt (n2i (LENGTH img.ihist)))
    else if sel = «record» then
      (case arg of
         VInt i =>
           (case nth (i2n i) (REVERSE img.ihist) of
              SOME r => reply img slot (VStr r)
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «objects» then reply img slot (vlist (MAP (obj_info img) img.iobjs))
    else if sel = «facets» then reply img slot (vlist (MAP facet_info img.ifacets))
    else if sel = «held» then
      reply img slot (vlist (MAP (λ(d, b). VTup [VStr (show_vid d); VStr b]) img.iheld))
    else if sel = «revoke» then
      (* the holder of a vat's control facet may pull any facet of it *)
      (case arg of
         VInt f => reply (img with ifacets := revoke_l [i2n f] img.ifacets) slot vunit
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «fork_at» then
      (case arg of
         VInt i => (let (img1, v) = fork_at img (MIN (i2n i) (LENGTH img.ihist)) in reply img1 slot v)
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «fork» then
      (* as it was before the record that carries this request *)
      (let (img1, v) = fork_at img (nsub (LENGTH img.ihist) 1) in reply img1 slot v)
    else if sel = «same» then
      (* the reference in this branch that corresponds to one into a vat it was forked from.
         A reference into any other vat corresponds to nothing here. *)
      (case arg of
         VRef v f ep ifc =>
           if v = img.ivat ∨ (is_branch img ∧ (v = img.ialias ∨ IS_SOME (ALOOKUP img.ipeers v))) then
             reply img slot (VRef (repoint img v) f ep ifc)
           else refuse img slot (VCon «BadArg» [])
       | _ => refuse img slot (VCon «BadArg» []))
    else refuse img slot (VCon «NotUnderstood» [])
End

(* ---- delivery: the one place a message becomes a call ---- *)


Definition to_obj_def:
  to_obj img (f:num) fc sel arg slot =
    case ALOOKUP img.iobjs fc.fobj of
      NONE => refuse img slot dead
    | SOME o =>
        if ¬o.olive then refuse img slot dead
        else if fc.fkd = KObj ∧ ¬arg_ok img o sel arg then refuse img slot (VCon «BadArg» [])
        else box_add (if fc.fonce then kill_facet img f else img) fc.fobj (BCall f sel arg slot)
End

Definition accept_def:
  accept img m =
    case m of
      Msg t sel arg slot =>
        (case t of
           VRef vat f ep ifc =>
             if ¬img.iborn ∧ ¬(f = 0 ∧ sel = «install») then (img with ihold := img.ihold ++ [m])
             else
               (case ALOOKUP img.ifacets f of
                  NONE => refuse img slot dead
                | SOME fc =>
                    if ¬fc.flive ∨ fc.fepoch ≠ ep then refuse img slot dead
                    else if ¬(fc.fall ∨ MEM sel fc.fallow) then refuse img slot (VCon «NotAllowed» [])
                    else
                      (let img1 = note_use img f fc in
                         (case fc.fkd of
                            KSlot q => resolve_req img1 f q sel arg
                          | KRev tgt => revoker img1 tgt sel arg slot
                          | KCtl => ctl img1 sel arg slot
                          | KKern => kern img1 sel arg slot
                          | KObj => to_obj img1 f fc sel arg slot
                          | KMeta => to_obj img1 f fc sel arg slot)))
         | _ => img)
End

(* ---- the meta facet: inspecting and changing an object ---- *)


Definition pend_wait_def:
  pend_wait pd =
    case pd of
      Waiting st ty lbl => SOME (st, ty, lbl)
    | Parked st ty lbl v r => SOME (st, ty, lbl)
    | _ => NONE
End

Definition pend_info_def:
  pend_info (q, pd) =
    let st = pend_strand pd in
    let (kind, detail) =
      (case pd of
         Waiting s ty lbl => («waiting», pp_ty 0 ty)
       | Parked s ty lbl v r => («parked», show_v v)
       | AtHole s h => («hole», h)
       | NoArm s v => («no arm», show_v v)) in
      VRec [(«detail», VStr detail); («handler», VStr st.shand); («id», VInt (n2i q));
            («kind», VStr kind); («label», VInt (n2i st.slbl))]
End

Definition refs_v_def:
  (refs_v (VInt i) = []) ∧
  (refs_v (VStr s) = []) ∧
  (refs_v (VCon c vs) = refs_vs vs) ∧
  (refs_v (VTup vs) = refs_vs vs) ∧
  (refs_v (VRec fs) = refs_fs fs) ∧
  (refs_v (VClo env p b) = refs_fs env) ∧
  (refs_v (VFn f vs) = refs_vs vs) ∧
  (refs_v (VRef vat f ep ifc) = [VRef vat f ep ifc]) ∧
  (refs_v (VSel i m) = []) ∧
  (refs_v (VAst e) = []) ∧
  (refs_v (VCode cls ds) = []) ∧
  (refs_vs [] = []) ∧
  (refs_vs (v::vs) = refs_v v ++ refs_vs vs) ∧
  (refs_fs [] = []) ∧
  (refs_fs ((n, v)::fs) = refs_v v ++ refs_fs fs)
End

Definition field_tys_def:
  field_tys img o =
    case find_class o.ocls img.idecls of
      SOME (ps, is, ms) => ps ++ state_fields o.omems
    | NONE => []
End

(* a frame as the code that is waiting, with _ where the value will go *)
Definition frame_src_def:
  frame_src f =
    case f of
      FList kd vs env es =>
        (case kd of
           KNode tag => pp 0 (ENode tag (MAP (λv. blank) vs ++ [blank] ++ es))
         | KQuote q => pp 0 (EQuote q))
    | FLet env p b => pp 0 (ELet p blank b)
    | FCase env arms => pp 0 (ECase blank arms)
    | FHandle env arms => pp 0 (EHandle blank arms)
End

Definition frame_env_def:
  frame_env f =
    case f of
      FList kd vs env es => env
    | FLet env p b => env
    | FCase env arms => env
    | FHandle env arms => env
End

(* a suspended strand as data: its continuation, innermost frame first, and its variables *)
Definition strand_info_def:
  strand_info st =
    VRec [(«frames», vlist (MAP (λf. VStr (frame_src f)) st.sstk));
          («handler», VStr st.shand);
          («vars», vlist (MAP (λ(k, v). VTup [VStr k; v]) (FLAT (MAP frame_env st.sstk))))]
End

(* an arm supplied for suspension point l is also written into the handler, for later requests *)
Definition patch_mem_def:
  patch_mem items m =
    case m of
      ENode (NMOn h v p) [b] =>
        ENode (NMOn h v p)
          [FOLDL (λe a. case a of
                          ENode (NArm h1 l p1) [b1] => if h1 = h then patch l [(p1, b1)] e else e
                        | _ => e) b items]
    | _ => m
End

Definition is_decl_def:
  is_decl d ⇔
    case d of
      ENode tag es =>
        (case tag of
           NData n vs cs opn => T
         | NExt n c ts => T
         | NIface n ss => T
         | NObject c ps is => T
         | _ => F)
    | _ => F
End

Definition is_arm_def:
  is_arm d ⇔ case d of ENode (NArm h l p) es => T | _ => F
End

Definition mem_key_def:
  mem_key m =
    case m of
      ENode tag es =>
        (case tag of
           NMState x t => strcat «s:» x
         | NMFun f ps => strcat «f:» f
         | NMOn s v p => strcat «o:» s
         | NMAny p => «any»
         | _ => «?»)
    | _ => «?»
End

Definition put_mem_def:
  (put_mem m [] = [m]) ∧
  (put_mem m (x::r) = if mem_key x = mem_key m then m :: r else x :: put_mem m r)
End

Definition merge_mems_def:
  (merge_mems old [] = old) ∧
  (merge_mems old (m::ms) = merge_mems (put_mem m old) ms)
End

Definition arms_for_def:
  (arms_for h (l:num) [] = []) ∧
  (arms_for h l (a::r) =
     case a of
       ENode (NArm h1 l1 p) [b] =>
         if h1 = h ∧ l1 = l then (p, b) :: arms_for h l r else arms_for h l r
     | _ => arms_for h l r)
End

Definition covers_def:
  (covers c [] ⇔ F) ∧
  (covers c ((p, b)::arms) ⇔
     (case p of
        PCon c1 ps => c1 = c ∨ covers c arms
      | PVar x => T
      | PWild => T
      | _ => covers c arms))
End

(* the constructors an upgrade adds to datatype tn *)
Definition new_ctors_def:
  (new_ctors tn [] = []) ∧
  (new_ctors tn (d::ds) =
     case d of
       ENode (NExt n c ts) es => if n = tn then c :: new_ctors tn ds else new_ctors tn ds
     | _ => new_ctors tn ds)
End

(* LANGUAGE.md 6.5: for a strand of the object waiting at a point where the
   reply is scrutinised, each constructor the upgrade adds to the reply type
   needs an arm, from the frame or from the upgrade *)
Definition owed_one_def:
  owed_one (n:num) items pd =
    case pend_wait pd of
      SOME (st, ty, lbl) =>
        if st.sobj ≠ n then []
        else
          (case (st.sstk, ty) of
             (FCase env fa :: r, TyC tn targs) =>
               MAP (λc. concat [st.shand; «#»; num_to_str lbl; « is waiting and has no case for »; c])
                   (FILTER (λc. ¬covers c (fa ++ arms_for st.shand lbl items)) (new_ctors tn items))
           | _ => [])
    | _ => []
End

Definition owed_def:
  (owed n items [] = []) ∧
  (owed n items ((q, pd)::r) = owed_one n items pd ++ owed n items r)
End

Definition new_states_def:
  (new_states old [] = []) ∧
  (new_states old (m::ms) =
     case m of
       ENode (NMState x t) es =>
         if MEM (mem_key m) (MAP mem_key old) then new_states old ms else m :: new_states old ms
     | _ => new_states old ms)
End

Definition redeclared_def:
  (redeclared old [] = []) ∧
  (redeclared old (m::ms) =
     case m of
       ENode (NMState x t) es =>
         if MEM (mem_key m) (MAP mem_key old) then
           strcat «a state field cannot be declared again: » x :: redeclared old ms
         else redeclared old ms
     | _ => redeclared old ms)
End


Definition add_arms_def:
  add_arms st arms =
    case st.sstk of
      (FCase env fa :: r) => (st with sstk := FCase env (fa ++ arms) :: r)
    | _ => st
End

(* the pending table after an upgrade of object n: arms attached; and the entries to wake *)
Definition up_pend_def:
  (up_pend ds (n:num) items [] = ([], [])) ∧
  (up_pend ds n items ((q, pd)::r) =
     let (ps, wake) = up_pend ds n items r in
       (case pd of
          Waiting st ty lbl =>
            ((q, Waiting (if st.sobj = n then add_arms st (arms_for st.shand lbl items) else st) ty lbl)
               :: ps, wake)
        | Parked st ty lbl v rz1 =>
            (let st1 = (if st.sobj = n then add_arms st (arms_for st.shand lbl items) else st) in
               if vcheck ds ty v then ((q, Waiting st1 ty lbl) :: ps, (st.sobj, BResume q v rz1) :: wake)
               else ((q, Parked st1 ty lbl v rz1) :: ps, wake))
        | NoArm st v =>
            if st.sobj = n ∧ ¬NULL (arms_for st.shand st.slbl items) then
              ((q, NoArm (add_arms st (arms_for st.shand st.slbl items)) v) :: ps,
               (n, BResume q v F) :: wake)
            else ((q, pd) :: ps, wake)
        | AtHole st h => ((q, pd) :: ps, wake)))
End

(* What installing `items` into object n would be refused for; [] when it would be accepted.

   The object is typed AS IT WOULD BE: the new declarations; the new members, with the arms
   written into the handlers they address; the fields it has; and every strand of it that is
   suspended, with the arms attached to its frame.  An arm is therefore typed twice: in the
   source, for requests to come, and in the frame of each strand that waits, in the types of
   the values that strand captured.  A strand whose frames would not be typed under the new
   code (a function it will call has changed type, say) refuses the upgrade until it is severed. *)
Definition upgrade_errs_def:
  upgrade_errs img (n:num) o items =
    case find_class o.ocls img.idecls of
      NONE => [«the object has no class»]
    | SOME (ps, is, ms0) =>
        (let ds1 = img.idecls ++ FILTER is_decl items in
         let newm = FILTER (λd. ¬is_decl d ∧ ¬is_arm d) items in
         let ms1 = MAP (patch_mem items) (merge_mems o.omems newm) in
         let (funs, st0) = check_items ds1 [] ds1 cst0 in
         let st1 = live_obj ds1 funs n o.ocls ps is ms1 o.oflds
                            (FST (up_pend ds1 n items img.ipend)) (st0 with cerrs := []) in
           REVERSE st0.cerrs ++ REVERSE st1.cerrs ++ redeclared o.omems newm ++
           owed n items img.ipend)
End

Definition wake_all_def:
  (wake_all img [] = img) ∧
  (wake_all img ((n, b)::r) = wake_all (box_add img n b) r)
End

Definition apply_upgrade_def:
  apply_upgrade img (n:num) o items =
    let ds1 = img.idecls ++ FILTER is_decl items in
    let newm = FILTER (λd. ¬is_decl d ∧ ¬is_arm d) items in
    let fresh_states = new_states o.omems newm in
    let o1 = (o with <| omems := MAP (patch_mem items) (merge_mems o.omems newm);
                        obox := (if NULL fresh_states then o.obox
                                 else BRun (init_seq fresh_states) :: o.obox) |>) in
    let (ps, wake) = up_pend ds1 n items img.ipend in
      wake_all ((set_obj n o1 img) with <| idecls := ds1; ipend := ps |>) wake
End

Definition fill_pend_def:
  (fill_pend (n:num) h x [] = ([], [])) ∧
  (fill_pend n h x ((q, pd)::r) =
     let (ps, wake) = fill_pend n h x r in
       (case pd of
          AtHole st g =>
            if st.sobj = n ∧ g = h then
              (case st.sctl of
                 CExp env e => ((q, AtHole (st with sctl := CExp env x) g) :: ps, (n, BResume q vunit F) :: wake)
               | _ => ((q, pd) :: ps, wake))
            else ((q, pd) :: ps, wake)
        | _ => ((q, pd) :: ps, wake)))
End

(* What filling hole h of object n with x would be refused for.  The term is typed where the
   hole stands: in the members, and in every strand that is parked at the hole, in the types
   of the values that strand holds. *)
Definition fill_errs_def:
  fill_errs img (n:num) o h x =
    case find_class o.ocls img.idecls of
      NONE => [«the object has no class»]
    | SOME (ps, is, ms0) =>
        (let (funs, st0) = check_items img.idecls [] img.idecls cst0 in
         let st1 = live_obj img.idecls funs n o.ocls ps is (fill_l h x o.omems) o.oflds
                            (FST (fill_pend n h x img.ipend)) (st0 with cerrs := []) in
           REVERSE st1.cerrs)
End

Definition vres_def:
  vres errs = if NULL errs then VCon «Ok» [vunit] else VCon «Err» [vlist (MAP VStr errs)]
End

Definition meta_call_def:
  meta_call img (n:num) o sel arg slot =
    if sel = «source» then reply img slot (vlist (MAP VAst o.omems))
    else if sel = «state» then
      reply img slot (vlist (MAP (λ(k, v). VTup [VStr k; v]) o.oflds))
    else if sel = «pending» then
      reply img slot (vlist (MAP pend_info (FILTER (λ(q, pd). (pend_strand pd).sobj = n) img.ipend)))
    else if sel = «holds» then reply img slot (vlist (refs_fs o.oflds))
    else if sel = «check» then
      reply img slot (vlist (MAP VStr (upgrade_errs img n o (asts_of (list_of_v arg)))))
    else if sel = «install» then
      (let items = asts_of (list_of_v arg) in
       let errs = upgrade_errs img n o items in
         if NULL errs then reply (apply_upgrade img n o items) slot (vres [])
         else reply img slot (vres errs))
    else if sel = «fill» then
      (case arg of
         VTup [VStr h; VAst x] =>
           (let errs = fill_errs img n o h x in
              if ¬NULL errs then reply img slot (vres errs)
              else
                (let (ps, wake) = fill_pend n h x img.ipend in
                 let o1 = (o with omems := fill_l h x o.omems) in
                   reply (wake_all ((set_obj n o1 img) with ipend := ps) wake) slot (vres [])))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «sever» then
      (case arg of
         VInt i =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME pd =>
                if (pend_strand pd).sobj = n then
                  reply (refuse (img with ipend := adel (i2n i) img.ipend)
                                (pend_strand pd).sslot (VCon «Severed» [])) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | NONE => refuse img slot (VCon «BadArg» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «set_state» then
      (case arg of
         VTup [VStr x; v] =>
           (case ALOOKUP (field_tys img o) x of
              SOME t =>
                if vcheck img.idecls t v then
                  reply (set_obj n (o with oflds := aupd x v o.oflds) img) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «strand» then
      (case arg of
         VInt i =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME pd => reply img slot (strand_info (pend_strand pd))
            | NONE => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «resume» then
      (* answer a waiting request by hand: the value is checked as a reply would be *)
      (case arg of
         VTup [VInt i; v] =>
           (case ALOOKUP img.ipend (i2n i) of
              SOME (Waiting st ty lbl) =>
                if st.sobj = n ∧ vcheck img.idecls ty v then
                  reply (box_add (kill_facet img (i2n i)) n (BResume (i2n i) v F)) slot vunit
                else refuse img slot (VCon «BadArg» [])
            | _ => refuse img slot (VCon «NoPart» []))
       | _ => refuse img slot (VCon «BadArg» []))
    else if sel = «kill» then reply (kill_obj (set_obj n o img) n) slot vunit
    else refuse img slot (VCon «NotUnderstood» [])
End

(* what an object answers when it has no handler of its own (PROTOCOL.md section 6) *)
Definition describe_def:
  describe img o =
    case find_class o.ocls img.idecls of
      NONE => o.ocls
    | SOME (ps, is, ms) =>
        concat [«object »; o.ocls; « : »; str_join « + » is; implode [CHR 10];
                str_join (implode [CHR 10])
                  (MAP (λi. case find_iface i img.idecls of
                              SOME ss => pp 0 (ENode (NIface i ss) [])
                            | NONE => i) is)]
End

Definition kernel_obj_def:
  kernel_obj img (n:num) o (f:num) sel arg slot =
    let is = (case find_class o.ocls img.idecls of SOME (ps, is1, ms) => is1 | NONE => []) in
      if sel = «describe» then reply img slot (VStr (describe img o))
      else if sel = «exists» then reply img slot (vbool T)
      else if sel = «get» then
        (case arg of
           VStr x =>
             (case (prop_ty img.idecls is x, ALOOKUP o.oflds x) of
                (SOME t, SOME v) => reply img slot v
              | _ => refuse img slot (VCon «NoPart» []))
         | _ => refuse img slot (VCon «BadArg» []))
      else if sel = «set» then
        (case arg of
           VTup [VStr x; v] =>
             (case prop_ty img.idecls is x of
                SOME t =>
                  if vcheck img.idecls t v then
                    reply (set_obj n (o with oflds := aupd x v o.oflds) img) slot vunit
                  else refuse img slot (VCon «BadArg» [])
              | NONE => refuse img slot (VCon «NoPart» []))
         | _ => refuse img slot (VCon «BadArg» []))
      else if sel = «restrict» then
        (case arg of
           VTup [VStr j; names; VInt g] =>
             (case k_restrict img f j (MAP (λv. case v of VStr s => s | _ => «») (list_of_v names)) g of
                (img1, SOME v) => reply img1 slot v
              | (img1, NONE) => refuse img1 slot dead)
         | _ => refuse img slot (VCon «BadArg» []))
      else refuse img slot (VCon «NotUnderstood» [])
End

(* ---- starting the next thing in a mailbox ---- *)

Definition find_on_def:
  (find_on sel [] = NONE) ∧
  (find_on sel (m::ms) =
     case m of
       ENode (NMOn s v p) [b] => if s = sel then SOME (p, v, b) else find_on sel ms
     | _ => find_on sel ms)
End

Definition find_any_def:
  (find_any [] = NONE) ∧
  (find_any (m::ms) =
     case m of
       ENode (NMAny p) [b] => SOME (p, b)
     | _ => find_any ms)
End

Definition next_ready_def:
  (next_ready [] = NONE) ∧
  (next_ready ((n, o)::r) =
     if o.olive ∧ ¬o.obusy ∧ ¬NULL o.obox then SOME (n, o) else next_ready r)
End

Definition start_def:
  start img (n:num) o =
    case o.obox of
      [] => img
    | (b::bs) =>
        (let o1 = (o with obox := bs) in
         let img1 = set_obj n o1 img in
           (case b of
              BRun e =>
                launch img1 n o1 ((strand0 n) with <| sctl := CExp [] e; sflds := o1.oflds;
                                                      shand := «#init» |>)
            | BResume q v rz1 =>
                (case ALOOKUP img1.ipend q of
                   NONE => img1
                 | SOME pd =>
                     (let st = pend_strand pd in
                      let ctl1 = (case pd of
                                    AtHole s h => st.sctl
                                  | _ => if rz1 then CRaise v else CVal v) in
                        launch (img1 with ipend := adel q img1.ipend) n o1
                               (st with <| sflds := o1.oflds; sctl := ctl1; souts := [] |>)))
            | BCall f sel arg slot =>
                (case ALOOKUP img1.ifacets f of
                   NONE => refuse img1 slot dead
                 | SOME fc =>
                     if fc.fkd = KMeta then meta_call img1 n o1 sel arg slot
                     else
                       (let st0 = ((strand0 n) with <| sslot := slot; sflds := o1.oflds;
                                                       shand := sel; stag := fc.ftag |>) in
                          (case find_on sel o1.omems of
                             SOME (p, v, body) =>
                               (case pmatch p arg [] of
                                  SOME env =>
                                    launch img1 n o1
                                      (st0 with sctl :=
                                         CExp (if v = «» then env else (v, VInt fc.ftag) :: env) body)
                                | NONE => refuse img1 slot (VCon «BadArg» []))
                           | NONE =>
                               (case find_any o1.omems of
                                  SOME (p, body) =>
                                    (case pmatch p (VTup [VSel fc.fiface sel; arg]) [] of
                                       SOME env => launch img1 n o1 (st0 with sctl := CExp env body)
                                     | NONE => refuse img1 slot (VCon «BadArg» []))
                                | NONE => kernel_obj img1 n o1 f sel arg slot))))))
End

(* ---- a slice of work ---- *)

(* A segment that is open is run on before anything else is accepted: a message, the kernel's
   own included, takes effect only between segments.  So a segment is one transition of the
   source machine (resSpecScript.sml, sstep), whatever arrives while it runs. *)
Definition run_def:
  (run 0 img = img) ∧
  (run (SUC k) img =
     case img.irun of
       (st::sts) => run k (advance (img with irun := sts) st)
     | [] =>
         (case img.ilocal of
            (m::ms) => run k (accept (img with ilocal := ms) m)
          | [] =>
              (case next_ready img.iobjs of
                 NONE => img
               | SOME (n, o) => run k (start img n o))))
End

(* a segment may use this many whole slices; then it is ended as if it had raised *)
Definition seg_max_def:
  seg_max = (64:num)
End

Definition end_long_def:
  end_long img =
    if img.iage < seg_max then img
    else
      (case img.irun of
         [] => (img with iage := 0)
       | (st::sts) =>
           fail_seg (img with <| irun := sts; iage := 0 |>) st
                    (VCon «Fail» [VStr «the segment did not end»]))
End

Definition slice_def:
  slice = (50000:num)
End

Definition busy_def:
  busy img ⇔ ¬NULL img.ilocal ∨ ¬NULL img.irun ∨ IS_SOME (next_ready img.iobjs)
End


(* ---- the two rules of the capture and the fork ---- *)

(* every frame carries the image's colour *)
Definition stamp_def:
  stamp (col:num) (dest, body) = concat [implode (enc_vid dest ++ enc_num col); body]
End

(* A vat that was told to speculate keeps its frames for the outside world, in order.  (A
   branch holds its effects where they are sent, in `send`, as messages.) *)
Definition hold_world_def:
  hold_world img =
    if img.ispec ∧ ¬is_branch img then
      (img with <| iheld := img.iheld ++ REVERSE (FILTER (λ(d, b). NULL d) img.iout);
                   iout := FILTER (λ(d, b). ¬NULL d) img.iout |>)
    else img
End

(* ---- the turn ---- *)

Definition consume_def:
  consume img cs =
    case cs of
      [] => img
    | (c::r1) =>
        if ORD c = 1 then
          (case dec_vid r1 of
             NONE => img
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => img
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => img
                     | SOME (dest, r4) =>
                         (case dec_nums 4 r4 of
                            SOME ([col; stream; part; parts], payload) =>
                              (let img1 = (img with <| icol := MAX img.icol col; ivat := dest |>) in
                                 if parts = 0 then notice img1 sender stream payload
                                 else
                                   (let (img2, ms) = link_in img1 sender stream part parts (implode payload) in
                                      FOLDL (deliver dest) img2 ms))
                          | _ => img))))
        else if ORD c = 2 then
          (case r1 of
             (p::k::bytes) =>
               (img with ilocal := img.ilocal ++
                  [Msg (VRef img.ivat 2 0 «») «device»
                       (VTup [VInt (n2i (ORD p)); VInt (n2i (ORD k)); VStr (implode bytes)]) NONE])
           | _ => img)
        else img
End

(* one record: consume it, do a slice of work, ask for another turn if work remains.  The
   frames are (destination, bytes after the colour), oldest first. *)
Definition turn_raw_def:
  turn_raw img r =
    let img1 = consume (img with <| iout := []; iturn := img.iturn + 1 |>) (explode r) in
    let img2 = run slice (end_long img1) in
    let img2a = (img2 with iage := (if NULL img2.irun then 0 else img2.iage + 1)) in
    let img3 = (if busy img2a ∧ ¬img2a.ipoked then
                  emit_remote (img2a with ipoked := T) img2a.ivat (enc_msg 0 0 «poke» vunit NONE)
                else img2a) in
    let img4 = hold_world img3 in
      ((img4 with iout := []), REVERSE img4.iout)
End

Definition turn_def:
  turn img r =
    let (img1, fs) = turn_raw img r in (img1, MAP (stamp img1.icol) fs)
End

(* ---- rebuilding a vat from a history ---- *)

(* SOME (number, payload) when the record is a rebuild frame *)
Definition ctl_frame_def:
  ctl_frame cs =
    case cs of
      [] => NONE
    | (c::r1) =>
        if ORD c ≠ 1 then NONE
        else
          (case dec_vid r1 of
             NONE => NONE
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => NONE
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => NONE
                     | SOME (dest, r4) =>
                         (case dec_nums 4 r4 of
                            SOME ([col; stream; part; parts], payload) =>
                              (* 3 a record, 4 go, 5 a snapshot; 7 is a notice to a live vat *)
                              if parts = 0 ∧ (case payload of [] => F | (k::x) => ORD k ≠ 7) then
                                SOME (stream, payload)
                              else NONE
                          | _ => NONE))))
End

(* the rebuilt image becomes a live vat under its own id: a branch of `old`, with a fresh link
   and a history that starts here *)
Definition go_live_def:
  go_live img new old =
    let img1 = (img with <| irep := F; ivat := new; ialias := old; ispec := T;
                            ipsend := img.isend; iprecv := img.irecv; isend := [];
                            irecv := []; iparts := []; iwhole := []; iout := []; ipoked := F;
                            ihist := []; ibase := «»; ictl := []; ictln := 0;
                            ipeers := []; iwant := []; inotes := []; ifloor := img.inext;
                            iused := []; iopen := [];
                            iheld := []; ibroken := F; isolo := F |>) in
      (img1 with ibase := encode_image img1)
End

Definition apply_ctl_def:
  apply_ctl img p =
    case p of
      [] => img
    | (k::bytes) =>
        if ORD k = 5 then
          (case decode_image (implode bytes) of
             SOME b => (b with <| irep := T; ictl := img.ictl; ictln := img.ictln;
                                  iearly := img.iearly; ispool := [] |>)
           | NONE => img)
        else if ORD k = 3 then
          (* one record of the history: the turn as it was.  Nothing it emitted is sent; what it
             emitted to other vats is kept, for a join *)
          (let (img1, fs) = turn_raw (img with ihist := implode bytes :: img.ihist) (implode bytes) in
             (img1 with ispool := REVERSE (FILTER (λ(d, b). ¬NULL d ∧ d ≠ img1.ivat) fs) ++ img1.ispool))
        else if ORD k = 4 then
          (case dec_vid bytes of
             NONE => img
           | SOME (new, r) =>
               (case dec_vid r of
                  NONE => img
                | SOME (old, r2) => go_live img new old))
        else img
End

Definition ctl_drain_def:
  (ctl_drain 0 img = img) ∧
  (ctl_drain (SUC k) img =
     if ¬img.irep then img
     else
       (case ALOOKUP img.ictl img.ictln of
          NONE => img
        | SOME p =>
            ctl_drain k (apply_ctl (img with <| ictl := adel img.ictln img.ictl;
                                                ictln := img.ictln + 1 |>) (explode p))))
End

Definition rinit_def:
  rinit =
    <| ivat := []; iborn := F; ihold := []; icol := 0; idecls := kernel_decls;
       iobjs := []; ifacets := [(0, facet0 0 KCtl «Ctl»); (1, facet0 0 KKern «»)]; irun := []; ipend := [];
       inext := 1; isend := []; irecv := []; iparts := []; iwhole := [];
       ispec := F; iheld := []; ipoked := F; ilocal := []; iout := []; iturn := 0;
       ifaults := []; ihist := []; ibase := «»; irep := F; ialias := []; ictl := []; ictln := 0;
       ipeers := []; ifloor := 0; iused := []; iopen := []; ispool := []; ipsend := []; iprecv := [];
       ibroken := F; iage := 0; iearly := []; iwant := []; inotes := []; isolo := F |>
End

(* a record of a live vat: kept in its history, then given to `turn` *)
Definition live_turn_def:
  live_turn img r = turn (img with ihist := r :: img.ihist) r
End

Definition early_turns_def:
  (early_turns img [] acc = (img, acc)) ∧
  (early_turns img (r::rs) acc =
     let (img1, outs) = live_turn img r in early_turns img1 rs (acc ++ outs))
End

(* The function host_prog hosts.  A record is kept in the image's history and given to `turn`,
   unless it is a rebuild frame, which only a vat that is not live reads.  An ordinary record
   that reaches a vat before its rebuild is complete (a device event of the fork's own window,
   a message that overtook the rebuild frames) is kept aside and consumed, in order, when the
   fork goes live. *)
Definition rturn_def:
  rturn img r =
    case ctl_frame (explode r) of
      NONE =>
        if img.irep then ((img with iearly := img.iearly ++ [r]), [])
        else live_turn img r
    | SOME (s, p) =>
        if img.iborn ∧ ¬img.irep then (img, [])
        else
          (let img0 = (if img.irep then img
                       else
                         (* the first rebuild frame: whatever this vat consumed before it was
                            consumed too early, by an image the rebuild replaces *)
                         (rinit with <| ivat := img.ivat; iearly := REVERSE img.ihist |>)) in
           let img1 = ctl_drain (LENGTH img0.ictl + 2)
                        (img0 with <| irep := T; ictl := (s, implode p) :: img0.ictl |>) in
             if img1.irep then (img1, [])
             else
               (let (img2, outs) = early_turns (img1 with iearly := []) img1.iearly [] in
                  if ¬busy img2 ∨ img2.ipoked then (img2, outs)
                  else
                    (let img3 = emit_remote (img2 with ipoked := T) img2.ivat
                                            (enc_msg 0 0 «poke» vunit NONE) in
                       ((img3 with iout := []),
                        outs ++ MAP (stamp img3.icol) (REVERSE img3.iout)))))
End

Definition rboot_def:
  rboot = ([] : mlstring list)
End
