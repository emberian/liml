(*
  netstore: journals and spools as hash-linked logs (design/NETSTORE.md).

  A log is named by (kind, vat): kind 0 the journal of the vat, kind 1 its
  spool.  Its head after n records is

      head 0     = genesis (kind, vat)
      head (n+1) = link (head n) (record n)

  so a head names every record before it.  This theory holds the decisions
  that do not involve a peer: the chain, the segment (a sealed run of
  records, named by the hash of its bytes, naming its predecessor), the head
  cell, the snapshot record, the truncation rule, and the check of a cut
  (a prefix of every journal and spool of a set of vats) against
  vatCut.consistent.
*)
Theory nsLog
Ancestors
  mlstring integer words resBase nsHash
Libs
  preamble

(* ---------- the chain ---------- *)

(* domain separation as in RFC 6962: a record, a link and a start are hashed
   under different first bytes, so none can be passed off as another *)
Definition leaf_def:
  leaf e = sha256 (CHR 0 :: e)
End

Definition link_def:
  link h e = sha256 (CHR 1 :: (h ++ leaf e))
End

Definition genesis_def:
  genesis (k, v) = sha256 (CHR 2 :: CHR k :: enc_vid v)
End

Definition chain_def:
  (chain h [] = h) ∧
  (chain h (e::es) = chain (link h e) es)
End

(* ---------- bytes ---------- *)

Definition enc_bytes_def:
  enc_bytes b = enc_num (LENGTH b) ++ b
End

Definition dec_bytes_def:
  dec_bytes cs =
    case dec_num cs of
      NONE => NONE
    | SOME (n, r) => take_n n r
End

Definition dec_many_def:
  (dec_many 0 cs = SOME ([], cs)) ∧
  (dec_many (SUC k) cs =
     case dec_bytes cs of
       NONE => NONE
     | SOME (b, r) =>
         (case dec_many k r of
            NONE => NONE
          | SOME (bs, r2) => SOME (b::bs, r2)))
End

Definition dec_lid_def:
  dec_lid cs =
    case cs of
      [] => NONE
    | (k::r) =>
        (case dec_vid r of
           NONE => NONE
         | SOME (v, r2) => SOME ((ORD k, v), r2))
End

Definition enc_lid_def:
  enc_lid (k, v) = CHR k :: enc_vid v
End

(* the name of a log in a cell name: j-0.3.1, s-0.3.1 *)
Definition vid_text_def:
  vid_text v = if NULL v then [#"w"] else FLAT (join [#"."] (MAP (λn. explode (num_to_str n)) v))
End

Definition lid_text_def:
  lid_text (k, v) = (if k = (0:num) then #"j" else #"s") :: #"-" :: vid_text v
End

(* ---------- segments ---------- *)

(* A sealed run of records of one log.  gbase is the head before its first
   record, gprev the name of the segment before it ([] for the first). *)
Datatype:
  seg = <| glog : num # num list ;
           gstart : num ;
           gbase : char list ;
           gprev : char list ;
           gents : char list list |>
End

Definition enc_seg_def:
  enc_seg g =
    explode «G3SEG1» ++ enc_lid g.glog ++ enc_num g.gstart ++ enc_bytes g.gbase ++
    enc_bytes g.gprev ++ enc_num (LENGTH g.gents) ++ FLAT (MAP enc_bytes g.gents)
End

Definition dec_seg_def:
  dec_seg cs =
    if TAKE 6 cs ≠ explode «G3SEG1» then NONE
    else
      case dec_lid (DROP 6 cs) of
        NONE => NONE
      | SOME (l, r1) =>
          (case dec_num r1 of
             NONE => NONE
           | SOME (st, r2) =>
               (case dec_bytes r2 of
                  NONE => NONE
                | SOME (b, r3) =>
                    (case dec_bytes r3 of
                       NONE => NONE
                     | SOME (p, r4) =>
                         (case dec_num r4 of
                            NONE => NONE
                          | SOME (n, r5) =>
                              (case dec_many n r5 of
                                 NONE => NONE
                               | SOME (es, r6) =>
                                   if NULL r6 then
                                     SOME <| glog := l; gstart := st; gbase := b; gprev := p; gents := es |>
                                   else NONE)))))
End

Definition seg_name_def:
  seg_name g = sha256 (enc_seg g)
End

Definition seg_end_def:
  seg_end g = g.gstart + LENGTH g.gents
End

Definition seg_head_def:
  seg_head g = chain g.gbase g.gents
End

(* Segments, newest first, as read back along their gprev names.  They are
   one unbroken run of one log from its genesis that ends at (n, h). *)
Definition segs_ok_def:
  (segs_ok l n h [] ⇔ n = 0 ∧ h = genesis l) ∧
  (segs_ok l n h (g::gs) ⇔
     g.glog = l ∧ seg_end g = n ∧ seg_head g = h ∧
     g.gprev = (case gs of [] => [] | (p::ps) => seg_name p) ∧
     segs_ok l g.gstart g.gbase gs)
End

(* the head cell of a log: how far it is sealed, the head there, the last segment *)
Definition enc_cell_def:
  enc_cell (n:num) h sg = explode «G3HEAD1» ++ enc_num n ++ enc_bytes h ++ enc_bytes sg
End

Definition dec_cell_def:
  dec_cell cs =
    if TAKE 7 cs ≠ explode «G3HEAD1» then NONE
    else
      case dec_num (DROP 7 cs) of
        NONE => NONE
      | SOME (n, r1) =>
          (case dec_bytes r1 of
             NONE => NONE
           | SOME (h, r2) =>
               (case dec_bytes r2 of
                  NONE => NONE
                | SOME (sg, r3) => if NULL r3 then SOME (n, h, sg) else NONE))
End

(* ---------- snapshots and truncation ---------- *)

(* A snapshot of a vat: its image as bytes (Res: encode_image), bound to the
   moment it was taken at: the vat has consumed zat journal records, whose
   head is zjh, and emitted zout frames, whose head is zoh. *)
Datatype:
  snap = <| zvat : num list ;
            zat : num ;
            zjh : char list ;
            zout : num ;
            zoh : char list ;
            zimg : char list |>
End

Definition enc_snap_def:
  enc_snap z =
    explode «G3SNAP1» ++ enc_vid z.zvat ++ enc_num z.zat ++ enc_bytes z.zjh ++
    enc_num z.zout ++ enc_bytes z.zoh ++ enc_bytes z.zimg
End

Definition snap_name_def:
  snap_name z = sha256 (enc_snap z)
End

(* What a holder of a journal knows when it asks to drop records below upto:
     tsnaps   the positions of snapshots it has CHECKED: it replayed the
              journal from the snapshot before (or from the start) and got
              this image, byte for byte
     tsealed  how far the journal is in sealed segments it holds
     tneeds   positions someone it serves still needs records from: a
              replica that is behind, a moment someone holds *)
Datatype:
  hold = <| tsnaps : num list ; tsealed : num ; tneeds : num list |>
End

(* forget: the records are gone from this machine.  Replay then starts at a
   checked snapshot at or above upto, and nobody served needs them. *)
Definition may_forget_def:
  may_forget t upto ⇔
    EXISTS (λp. upto ≤ p) t.tsnaps ∧ EVERY (λn. upto ≤ n) t.tneeds
End

(* archive: the records leave the hot log and stay in sealed segments.
   Nothing is lost; no snapshot is needed. *)
Definition may_archive_def:
  may_archive t upto ⇔ upto ≤ t.tsealed
End

(* A spool's frames below upto may be dropped when every one of them is
   acknowledged by its receiver (unacked lists the indices that are not), and
   the sender will never be replayed from before them (its newest checked
   snapshot has emitted at least upto frames: zout). *)
Definition spool_may_drop_def:
  spool_may_drop (snap_out:num) unacked upto ⇔
    upto ≤ snap_out ∧ EVERY (λi. upto ≤ i) unacked
End

(* ---------- cuts ---------- *)

(* What a cut is on the wire: for each vat a prefix of its journal and of its
   spool, with the heads the sender claims for them. *)
Datatype:
  cutv = <| cvat : num list ;
            cjrn : char list list ;
            cjh : char list ;
            cout : char list list ;
            coh : char list |>
End

Datatype:
  cfault = BadHead (num list) num            (* the records of this log do not hash to the claimed head *)
         | Unsent (num list) (num list) num   (* vat consumed (sender, index); the cut has no such frame *)
         | Altered (num list) (num list) num  (* the frame in the sender's spool is not the one consumed *)
         | NotFor (num list) (num list) num   (* the frame is addressed to another vat *)
         | Twice (num list) (num list) num    (* consumed twice *)
         | Outside (num list) (num list)      (* the sender is not in the cut *)
         | Garbled (num list) num             (* a delivery record that does not parse *)
End

(* a delivery record: 1 :: enc_vid sender ++ enc_num index ++ frame *)
Definition dec_delivery_def:
  dec_delivery r =
    case r of
      [] => NONE
    | (t::r1) =>
        if ORD t ≠ 1 then NONE
        else
          (case dec_vid r1 of
             NONE => NONE
           | SOME (u, r2) =>
               (case dec_num r2 of
                  NONE => NONE
                | SOME (i, frame) => SOME (u, i, frame)))
End

Definition frame_to_def:
  frame_to f = case dec_vid f of NONE => [] | SOME (d, r) => d
End

Definition find_cutv_def:
  (find_cutv u [] = NONE) ∧
  (find_cutv u (c::cs) = if c.cvat = u then SOME c else find_cutv u cs)
End

(* the faults of one journal record of vat v, given what earlier records consumed *)
Definition rec_faults_def:
  rec_faults cut v n seen r =
    case r of
      [] => ([], seen)
    | (t::rest) =>
        if ORD t ≠ 1 then ([], seen)
        else
          case dec_delivery r of
            NONE => ([Garbled v n], seen)
          | SOME (u, i, frame) =>
              if MEM (u, i) seen then ([Twice v u i], seen)
              else if NULL u then ([], (u, i) :: seen)       (* from the outside world: an input *)
              else
                case find_cutv u cut of
                  NONE => ([Outside v u], (u, i) :: seen)
                | SOME c =>
                    (case nth i c.cout of
                       NONE => ([Unsent v u i], (u, i) :: seen)
                     | SOME f =>
                         if f ≠ frame then ([Altered v u i], (u, i) :: seen)
                         else if frame_to f ≠ v then ([NotFor v u i], (u, i) :: seen)
                         else ([], (u, i) :: seen))
End

Definition jrn_faults_def:
  (jrn_faults cut v n seen [] = []) ∧
  (jrn_faults cut v n seen (r::rs) =
     let (fs, seen2) = rec_faults cut v n seen r in
       fs ++ jrn_faults cut v (n + 1) seen2 rs)
End

Definition head_faults_def:
  head_faults c =
    (if chain (genesis (0, c.cvat)) c.cjrn = c.cjh then [] else [BadHead c.cvat 0]) ++
    (if chain (genesis (1, c.cvat)) c.cout = c.coh then [] else [BadHead c.cvat 1])
End

(* every fault of a cut; [] exactly when it is one this machine will restore *)
Definition cut_faults_def:
  cut_faults cut =
    FLAT (MAP head_faults cut) ++
    FLAT (MAP (λc. jrn_faults cut c.cvat 0 [] c.cjrn) cut)
End

Definition cut_ok_def:
  cut_ok cut ⇔ NULL (cut_faults cut)
End
