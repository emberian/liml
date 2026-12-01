(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the specification machine as a function, for running a whole system
  of vats in one process.  It is vatSys with the widened base
  (PROTOCOL.md section 2) and a fixed schedule: records are delivered in
  the order they were emitted.  Every vat id runs rturn from rinit; a vat
  exists here once a record has been delivered to it.  The outside world
  is the list sworld of frames addressed to [].

  This is a way to run and test rturn with no transport.  The real
  transport (machine/, Rust) delivers the same records in other orders.
*)
Theory resSim
Ancestors
  mlstring integer resBase resSyntax resText resCodec resExt resCheck resMachine resSnap resKernel
Libs
  preamble

Datatype:
  sys = <| svats : (num list # image) list;
           squeue : (num list # mlstring) list;     (* destination, record: undelivered *)
           sidx : (num list # num) list;            (* next message index of each sender *)
           swstream : (num list # num) list;        (* the world's next stream number to each vat *)
           sworld : mlstring list |>                (* frames for the world, latest first *)
End

Definition sys0_def:
  sys0 = <| svats := []; squeue := []; sidx := []; swstream := []; sworld := [] |>
End

(* the record the transport makes of message i of sender u (vatSys rec_of, widened) *)
Definition rec_of_def:
  rec_of u (i:num) frame = concat [implode (CHR 1 :: (enc_vid u ++ enc_num i)); frame]
End

Definition frame_dest_def:
  frame_dest f = case dec_vid (explode f) of SOME (d, r) => d | NONE => []
End

(* sender u emits one frame *)
Definition sys_emit_def:
  sys_emit u s frame =
    let d = frame_dest frame in
      if NULL d then (s with sworld := frame :: s.sworld)
      else
        (let i = (case ALOOKUP s.sidx u of SOME n => n | NONE => 0) in
           (s with <| sidx := aupd u (i + 1) s.sidx;
                      squeue := s.squeue ++ [(d, rec_of u i frame)] |>))
End

(* one delivery *)
Definition sys_step_def:
  sys_step s =
    case s.squeue of
      [] => s
    | ((d, r)::q) =>
        (let img = (case ALOOKUP s.svats d of SOME x => x | NONE => rinit) in
         let (img1, outs) = rturn img r in
           FOLDL (sys_emit d) (s with <| squeue := q; svats := aupd d img1 s.svats |>) outs)
End

Definition sys_run_def:
  (sys_run 0 s = s) ∧
  (sys_run (SUC k) s = if NULL s.squeue then s else sys_run k (sys_step s))
End

(* the world sends a message of colour col to facet f of vat d *)
Definition world_col_msg_def:
  world_col_msg s d (col:num) (f:num) sel arg =
    let n = (case ALOOKUP s.swstream d of SOME x => x | NONE => 0) in
    let frame = stamp col (d, implode (enc_num n ++ enc_num 0 ++ enc_num 1 ++ enc_msg f 0 sel arg NONE)) in
      sys_emit [] (s with swstream := aupd d (n + 1) s.swstream) frame
End

Definition world_msg_def:
  world_msg s d (f:num) sel arg = world_col_msg s d 0 f sel arg
End

(* The world starts capture k at vat d (vatMarker: "the outside world injecting one message of
   colour k to each vat").  The colour is in the frame; the message itself does nothing. *)
Definition world_mark_def:
  world_mark s d (k:num) = world_col_msg s d k 0 «mark» (VInt (n2i k))
End

Definition world_mark_all_def:
  world_mark_all s (k:num) = FOLDL (λs1 (v, img). world_mark s1 v k) s s.svats
End

(* a device of the world raises an event at vat d (machine/: record kind 2) *)
Definition world_event_def:
  world_event s d (port:num) (kind:num) bytes =
    (s with squeue := s.squeue ++ [(d, concat [implode [CHR 2; CHR port; CHR kind]; bytes])])
End

(* start vat d on a program: the Install message, its arguments the ports of the
   machine and the vat.s own control reference *)
Definition sys_boot_def:
  sys_boot s d cls src ports =
    let (ds, err) = parse_items src in
      if err ≠ «» then (s, err)
      else
        (world_msg s d 0 «install»
           (VTup [VCode cls ds; VTup (MAP (λp. VRef [] p 0 «Port») ports ++ [VRef d 0 0 «Ctl»])]), «»)
End

(* a capture of the quiescent system, and its restore: every image through the codec *)
Definition sys_capture_def:
  sys_capture s = MAP (λ(v, img). (v, encode_image img)) s.svats
End

Definition sys_restore_def:
  sys_restore s cap =
    case opt_all (MAP (λ(v, x). case decode_image x of SOME img => SOME (v, img) | NONE => NONE) cap) of
      NONE => NONE
    | SOME vats => SOME (s with svats := vats)
End
