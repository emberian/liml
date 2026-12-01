(*
  netstore: the replicator (design/NETSTORE.md sections 4 and 5).

  One function, ns_step : ns -> event -> ns # command list, is the whole of
  the program that keeps this machine's copy of every log and tells its peers.
  An event is a device record of the machine (design/MACHINE.md) without its
  leading 2; a command is the argument of g3cmd.  The devices it uses:

    port 10  logs      LIST, READ, APPEND   the journals and spools, and replicas
    port 5   store     PUT, SET, GET        segments, head cells, the status cell
    port 7   network   SEND / FRAME         to and from the other machines
    port 3   clock     TIMER                the beat

  The wire loses, repeats and reorders frames and does not forge them
  (MACHINE.md section 10), so every message is a statement that stays true
  and may be heard any number of times:

    HAVE  log n h           "I hold the first n records of log; their head is h"
    WANT  log i off k       "send me record i from byte off, and up to k records"
    DATA  log i total off b "bytes off.. of record i, which is total bytes long"

  A replica takes record i only when it holds exactly i records, takes the
  bytes of a record only in order, and hands the whole record to the device,
  whose append is idempotent.  Nothing else is remembered about a peer, so
  nothing is lost when this process is killed.
*)
Theory nsSync
Ancestors
  mlstring integer words resBase nsHash nsLog
Libs
  preamble

(* ---------- numbers on the device's side ---------- *)

Definition le_bytes_def:
  (le_bytes 0 (n:num) = []) ∧
  (le_bytes (SUC k) n = CHR (n MOD 256) :: le_bytes k (n DIV 256))
End

Definition rd_le_def:
  (rd_le 0 cs = (0:num)) ∧
  (rd_le (SUC k) cs =
     case cs of
       [] => 0
     | (c::r) => ORD c + 256 * rd_le k r)
End

(* ---------- one log, as this machine holds it ---------- *)

Datatype:
  nlog = <| lid : num # num list ;
            lloc : bool ;                 (* a vat of this machine writes it *)
            lst : num ;                   (* 0 its head cell is being read; 1 ready; 2 forked: frozen *)
            ldev : num ;                  (* records the device held when last asked *)
            lcount : num ;                (* records known durable here, in the chain *)
            lhead : char list ;           (* the head after lcount records *)
            lnext : num ;                 (* records handed to the device (replica), or read (local) *)
            lheadn : char list ;          (* the head after lnext records *)
            lpend : (num # char list # char list) list ;   (* appends not answered: index, head after, bytes *)
            lbusy : bool ;                (* a read for the chain is outstanding *)
            lparts : char list list ;     (* the pieces of record lnext received, newest first *)
            lpartn : num ;                (* their length together *)
            lwend : num ;                 (* records below this have been asked for *)
            lsrc : char list ;            (* the peer that claimed most: its station *)
            lsrcn : num ;                 (* how many records it claimed *)
            lsrch : char list ;           (* and their head *)
            lsegn : num ;                 (* the open segment starts here *)
            lsegh : char list ;           (* the head there *)
            lsegp : char list ;           (* the name of the segment before *)
            lsege : char list list ;      (* its records, newest first *)
            lsegb : num |>                (* their bytes *)
End

Datatype:
  nwait = WCell (num # num list)                        (* store GET of a head cell *)
        | WChain (num # num list) num                   (* logs READ, for the chain *)
        | WServe (num # num list) num num (char list)   (* logs READ, for a peer: index, offset, station *)
        | WAppend (num # num list) num                  (* logs APPEND *)
        | WList
        | WWrite                                        (* a store write whose answer is only checked *)
End

Datatype:
  ns = <| nme : char list ;                   (* this station, from BOOT *)
          nlogs : nlog list ;
          nreq : num ;
          nwaits : (num # nwait) list ;
          nstat : char list ;                 (* the status cell as last written *)
          nsaid : char list list |>           (* alarms, newest first *)
End

Definition ns0_def:
  ns0 = <| nme := []; nlogs := []; nreq := 1; nwaits := []; nstat := []; nsaid := [] |>
End

(* how many records a segment holds, the bytes at which it is sealed sooner,
   the bytes of a record one frame carries, frames sent for one request,
   records asked for at once, microseconds between beats *)
Definition seg_recs_def:
  seg_recs = (16 : num)
End
Definition seg_bytes_def:
  seg_bytes = (262144 : num)
End
Definition chunk_def:
  chunk = (1100 : num)
End
Definition window_def:
  window = (8 : num)
End
Definition ahead_def:
  ahead = (8 : num)
End
Definition beat_def:
  beat = (50000 : num)
End

Definition new_log_def:
  new_log l loc dev =
    <| lid := l; lloc := loc; lst := 0; ldev := dev; lcount := 0; lhead := genesis l;
       lnext := 0; lheadn := genesis l; lpend := []; lbusy := F; lparts := []; lpartn := 0;
       lwend := 0; lsrc := []; lsrcn := 0; lsrch := []; lsegn := 0; lsegh := genesis l;
       lsegp := []; lsege := []; lsegb := 0 |>
End

Definition find_log_def:
  (find_log l [] = NONE) ∧
  (find_log l (x::xs) = if x.lid = l then SOME x else find_log l xs)
End

Definition put_log_def:
  (put_log x [] = [x]) ∧
  (put_log x (y::ys) = if y.lid = x.lid then x :: ys else y :: put_log x ys)
End

(* ---------- commands ---------- *)

Definition cmd_timer_def:
  cmd_timer = [CHR 3; CHR 2] ++ le_bytes 4 1 ++ le_bytes 8 beat
End

Definition cmd_list_def:
  cmd_list q = [CHR 10; CHR 4] ++ le_bytes 4 q
End

Definition cmd_read_def:
  cmd_read q l i = [CHR 10; CHR 2] ++ le_bytes 4 q ++ enc_lid l ++ enc_num i
End

Definition cmd_append_def:
  cmd_append q l i b = [CHR 10; CHR 3] ++ le_bytes 4 q ++ enc_lid l ++ enc_num i ++ b
End

Definition cmd_store_def:
  cmd_store (opn:num) q name b = [CHR 5; CHR opn] ++ le_bytes 4 q ++ [CHR (LENGTH name)] ++ name ++ b
End

Definition cmd_get_def:
  cmd_get q name = cmd_store 3 q name (le_bytes 4 0 ++ le_bytes 4 1048576)
End

Definition cmd_send_def:
  cmd_send dst payload = [CHR 7; CHR 1] ++ dst ++ payload
End

Definition everyone_def:
  everyone = [CHR 255; CHR 255; CHR 255; CHR 255; CHR 255; CHR 255]
End

Definition cell_name_def:
  cell_name l = explode «ns/log/» ++ lid_text l
End

Definition seg_cell_def:
  seg_cell name = explode «ns/seg/» ++ hex_of name
End

(* ---------- wire messages ---------- *)

Definition msg_have_def:
  msg_have x = enc_lid x.lid ++ enc_num x.lcount ++ x.lhead
End

Definition msg_want_def:
  msg_want l (i:num) (off:num) (k:num) = [CHR 78; CHR 2] ++ enc_lid l ++ enc_num i ++ enc_num off ++ enc_num k
End

Definition msg_data_def:
  msg_data l (i:num) (total:num) (off:num) b =
    [CHR 78; CHR 3] ++ enc_lid l ++ enc_num i ++ enc_num total ++ enc_num off ++ b
End

(* HAVE frames holding at most 24 logs each *)
Definition have_frames_def:
  (have_frames (k:num) acc [] = if NULL acc then [] else [cmd_send everyone ([CHR 78; CHR 1] ++ acc)]) ∧
  (have_frames k acc (x::xs) =
     if k = 24 then cmd_send everyone ([CHR 78; CHR 1] ++ acc) :: have_frames 1 (msg_have x) xs
     else have_frames (k + 1) (acc ++ msg_have x) xs)
End

(* the frames that carry record b of log l from byte off: at most n of them *)
Definition data_frames_def:
  (data_frames 0 dst l i total off b = []) ∧
  (data_frames (SUC n) dst l i total off b =
     cmd_send dst (msg_data l i total off (TAKE chunk b)) ::
     (if LENGTH b ≤ chunk then [] else data_frames n dst l i total (off + chunk) (DROP chunk b)))
End

(* ---------- the chain and the segment ---------- *)

Definition say_def:
  say s text = (s with nsaid := TAKE 20 (text :: s.nsaid))
End

Definition fresh_def:
  fresh s w = (s.nreq, (s with <| nreq := s.nreq + 1; nwaits := (s.nreq, w) :: s.nwaits |>))
End

(* Record lcount of x is durable here: it enters the open segment, and the
   segment is sealed when it is full.  Sealing is two store commands, in this
   order: the segment under the name its bytes hash to (PUT: writing it twice
   is writing it once), then the head cell (SET).  A stop between the two
   leaves the old cell, and the same segment is made again. *)
Definition settle_def:
  settle s x h e =
    let x1 = (x with <| lcount := x.lcount + 1; lhead := h; lsege := e :: x.lsege;
                         lsegb := x.lsegb + LENGTH e |>) in
      if LENGTH x1.lsege < seg_recs ∧ x1.lsegb < seg_bytes then (s, x1, [])
      else
        (let g = <| glog := x1.lid; gstart := x1.lsegn; gbase := x1.lsegh; gprev := x1.lsegp;
                    gents := REVERSE x1.lsege |> in
         let name = seg_name g in
         let (q1, s1) = fresh s WWrite in
         let (q2, s2) = fresh s1 WWrite in
           (s2,
            (x1 with <| lsegn := x1.lcount; lsegh := h; lsegp := name; lsege := []; lsegb := 0 |>),
            [cmd_store 1 q1 (seg_cell name) (enc_seg g);
             cmd_store 2 q2 (cell_name x1.lid) (enc_cell x1.lcount h name)]))
End

(* Two holders of one log disagree about the same position: the log has
   forked.  It is frozen here: nothing more is appended to it, what is held
   is still said and served (so every holder comes to know), and the
   evidence is kept. *)
Definition forked_def:
  forked s x n mine theirs who =
    let (q, s1) = fresh s WWrite in
    let s2 = say s1 (explode «FORK » ++ lid_text x.lid ++ explode « at » ++ explode (num_to_str n)) in
      (s2, (x with lst := 2),
       [cmd_store 2 q (explode «ns/fork/» ++ lid_text x.lid)
          (enc_num n ++ enc_bytes mine ++ enc_bytes theirs ++ enc_bytes who)])
End

(* after lcount moved: does it now stand where a peer made a claim? *)
Definition check_claim_def:
  check_claim s x =
    if x.lst = 1 ∧ x.lcount = x.lsrcn ∧ 0 < x.lsrcn ∧ x.lhead ≠ x.lsrch then
      forked s x x.lcount x.lhead x.lsrch x.lsrc
    else (s, x, [])
End

(* ask the device for the next record this machine has and the chain lacks *)
Definition pull_def:
  pull s x =
    if x.lst = 1 ∧ ¬x.lbusy ∧ NULL x.lpend ∧ x.lnext < x.ldev then
      (let (q, s1) = fresh s (WChain x.lid x.lnext) in
         (s1, (x with lbusy := T), [cmd_read q x.lid x.lnext]))
    else (s, x, [])
End

(* ask the best claimant for what this replica lacks *)
Definition want_def:
  want x =
    if x.lst = 1 ∧ ¬x.lloc ∧ x.lnext < x.lsrcn ∧ x.ldev ≤ x.lnext then
      (let k = MIN ahead (nsub x.lsrcn x.lnext) in
         ((x with lwend := x.lnext + k), [cmd_send x.lsrc (msg_want x.lid x.lnext x.lpartn k)]))
    else (x, [])
End

(* ---------- the status cell ---------- *)

Definition status_line_def:
  status_line x =
    lid_text x.lid ++ [#" "] ++ explode (num_to_str x.lcount) ++ [#" "] ++ hex_of x.lhead ++
    (if x.lloc then explode « local» else explode « replica») ++
    (if x.lst = 2 then explode « FORKED» else if x.lst = 0 then explode « opening» else []) ++ [#"\n"]
End

Definition status_def:
  status s =
    FLAT (MAP status_line (FILTER (λx. 0 < x.lcount ∨ x.lst = 2) s.nlogs)) ++
    FLAT (MAP (λa. explode «! » ++ a ++ [#"\n"]) (REVERSE s.nsaid))
End

(* ---------- events ---------- *)

(* the beat: list the logs, say what is held, ask for what is missing *)
Definition on_beat_def:
  on_beat s =
    let (q, s1) = fresh s WList in
    let ready = FILTER (λx. x.lst ≠ 0 ∧ 0 < x.lcount) s1.nlogs in
    let asked = MAP want s1.nlogs in
    let s2 = (s1 with nlogs := MAP FST asked) in
    let text = status s2 in
    let (s3, wr) =
      (if text = s2.nstat then (s2, [])
       else (let (q2, s4) = fresh s2 WWrite in
               ((s4 with nstat := text), [cmd_store 2 q2 (explode «ns/status») text]))) in
      (s3, [cmd_timer; cmd_list q] ++ have_frames 0 [] ready ++ FLAT (MAP SND asked) ++ wr)
End

(* the device's list of logs: kind, local, vat, count; one after another *)
Definition dec_listing_def:
  (dec_listing 0 cs = []) ∧
  (dec_listing (SUC fuel) cs =
     case cs of
       (k::loc::r) =>
         (case dec_vid r of
            NONE => []
          | SOME (v, r2) =>
              (case dec_num r2 of
                 NONE => []
               | SOME (n, r3) => ((ORD k, v), ORD loc ≠ 0, n) :: dec_listing fuel r3))
     | _ => [])
End

(* a log seen for the first time: read its head cell before anything else *)
Definition open_log_def:
  open_log s l loc dev =
    let (q, s1) = fresh s (WCell l) in
      ((s1 with nlogs := put_log (new_log l loc dev) s1.nlogs), [cmd_get q (cell_name l)])
End

Definition on_listed_def:
  (on_listed s [] = (s, [])) ∧
  (on_listed s ((l, loc, n)::rest) =
     if NULL (SND l) ∨ n = 0 then on_listed s rest
     else
       case find_log l s.nlogs of
         NONE =>
           (let (s1, c1) = open_log s l loc n in
            let (s2, c2) = on_listed s1 rest in (s2, c1 ++ c2))
       | SOME x =>
           (let (s1, x1, c1) = pull s (x with <| ldev := n; lloc := loc |>) in
            let (s2, c2) = on_listed (s1 with nlogs := put_log x1 s1.nlogs) rest in (s2, c1 ++ c2)))
End

(* the head cell arrived (or there is none): the log is ready *)
Definition on_cell_def:
  on_cell s l (st:num) body =
    case find_log l s.nlogs of
      NONE => (s, [])
    | SOME x =>
        (let x1 =
           (case (if st = 0 then dec_cell body else NONE) of
              SOME (n, h, sg) =>
                (if n ≤ x.ldev then
                   (x with <| lst := 1; lcount := n; lhead := h; lnext := n; lheadn := h;
                              lsegn := n; lsegh := h; lsegp := sg |>)
                 else (x with lst := 1))     (* the log is shorter than its cell: the chain starts again *)
            | NONE => (x with lst := 1)) in
         let (s1, x2, c1) = pull s x1 in
           ((s1 with nlogs := put_log x2 s1.nlogs), c1))
End

(* a record read for the chain *)
Definition on_chain_def:
  on_chain s l i (st:num) body =
    case find_log l s.nlogs of
      NONE => (s, [])
    | SOME x =>
        if st ≠ 0 ∨ i ≠ x.lnext ∨ x.lst ≠ 1 then ((s with nlogs := put_log (x with lbusy := F) s.nlogs), [])
        else
          (let h = link x.lheadn body in
           let (s1, x1, c1) = settle s (x with <| lnext := i + 1; lheadn := h; lbusy := F |>) h body in
           let (s2, x2, c2) = check_claim s1 x1 in
           let (s3, x3, c3) = pull s2 x2 in
             ((s3 with nlogs := put_log x3 s3.nlogs), c1 ++ c2 ++ c3))
End

(* a record read for a peer *)
Definition on_serve_def:
  on_serve l i off dst (st:num) body =
    if st ≠ 0 then []
    else data_frames window dst l i (LENGTH body) off (DROP off body)
End

Definition find_pend_def:
  (find_pend i [] = NONE) ∧
  (find_pend i ((j, h, e)::r) = if i = j then SOME (h, e) else find_pend i r)
End

(* the device answered an append *)
Definition on_appended_def:
  on_appended s l i (st:num) =
    case find_log l s.nlogs of
      NONE => (s, [])
    | SOME x =>
        (case find_pend i x.lpend of
           NONE => (s, [])
         | SOME (h, e) =>
             if (st = 0 ∨ st = 1) ∧ i = x.lcount then
               (let (s1, x1, c1) = settle s (x with lpend := FILTER (λp. FST p ≠ i) x.lpend) h e in
                let (s2, x2, c2) = check_claim s1 x1 in
                  ((s2 with nlogs := put_log x2 s2.nlogs), c1 ++ c2))
             else if st = 2 then
               (let (s1, x1, c1) = forked s x i h [] x.lsrc in
                  ((s1 with nlogs := put_log (x1 with lpend := []) s1.nlogs), c1))
             else
               (* not appended: go back to what is durable *)
               (let x1 = (x with <| lpend := []; lnext := x.lcount; lheadn := x.lhead; lparts := [];
                                    lpartn := 0; lwend := x.lcount |>) in
                let s1 = say s (explode «append refused: » ++ lid_text l) in
                  ((s1 with nlogs := put_log x1 s1.nlogs), [])))
End

(* HAVE: a peer's claim about one log *)
Definition on_have_def:
  on_have s src l n h =
    case find_log l s.nlogs of
      NONE => if n = 0 then (s, []) else open_log s l F 0
    | SOME x =>
        if x.lst ≠ 1 then (s, [])
        else if n = x.lcount ∧ 0 < n ∧ h ≠ x.lhead then
          (let (s1, x1, c1) = forked s x n x.lhead h src in
             ((s1 with nlogs := put_log x1 s1.nlogs), c1))
        else if 0 < n ∧ n = x.lsrcn ∧ h ≠ x.lsrch then
          (* two peers claim different heads for the same position *)
          (let (s1, x1, c1) = forked s x n x.lsrch h src in
             ((s1 with nlogs := put_log x1 s1.nlogs), c1))
        else if x.lcount < n ∧ (x.lsrcn < n ∨ x.lsrcn ≤ x.lcount) then
          (let x1 = (x with <| lsrc := src; lsrcn := n; lsrch := h |>) in
           let s1 = (if x.lloc ∧ x.lsrcn ≤ x.lcount
                     then say s (explode «a peer holds more of » ++ lid_text l ++ explode « than its writer»)
                     else s) in
             ((s1 with nlogs := put_log x1 s1.nlogs), []))
        else (s, [])
End

Definition on_haves_def:
  (on_haves 0 s src cs = (s, [])) ∧
  (on_haves (SUC fuel) s src cs =
     case dec_lid cs of
       NONE => (s, [])
     | SOME (l, r1) =>
         (case dec_num r1 of
            NONE => (s, [])
          | SOME (n, r2) =>
              (let (s1, c1) = on_have s src l n (TAKE 32 r2) in
               let (s2, c2) = on_haves fuel s1 src (DROP 32 r2) in (s2, c1 ++ c2))))
End

(* WANT: read up to k durable records for the peer, the first from byte off *)
Definition serve_reads_def:
  (serve_reads 0 s l i off src lim = (s, [])) ∧
  (serve_reads (SUC k) s l i off src lim =
     if lim ≤ i then (s, [])
     else
       (let (q, s1) = fresh s (WServe l i off src) in
        let (s2, c2) = serve_reads k s1 l (i + 1) 0 src lim in
          (s2, cmd_read q l i :: c2)))
End

Definition on_want_def:
  on_want s src l i off k =
    case find_log l s.nlogs of
      NONE => (s, [])
    | SOME x => if x.lst ≠ 0 then serve_reads (MIN k ahead) s l i off src x.lcount else (s, [])
End

(* DATA: the next bytes of the next record, or nothing *)
Definition on_data_def:
  on_data s src l i total off b =
    case find_log l s.nlogs of
      NONE => (s, [])
    | SOME x =>
        if x.lst ≠ 1 ∨ x.lloc ∨ i ≠ x.lnext ∨ off ≠ x.lpartn ∨ x.lnext < x.ldev ∨
           total < off + LENGTH b ∨ window ≤ LENGTH x.lpend then (s, [])
        else if off + LENGTH b < total then
          (let x1 = (x with <| lparts := b :: x.lparts; lpartn := off + LENGTH b |>) in
           let more = (if (x1.lpartn DIV chunk) MOD window = 0
                       then [cmd_send src (msg_want l i x1.lpartn 1)] else []) in
             ((s with nlogs := put_log x1 s.nlogs), more))
        else
          (let e = FLAT (REVERSE (b :: x.lparts)) in
           let h = link x.lheadn e in
           let (q, s1) = fresh s (WAppend l i) in
           let x1 = (x with <| lnext := i + 1; lheadn := h; lpend := x.lpend ++ [(i, h, e)];
                                lparts := []; lpartn := 0 |>) in
           let (x2, c2) = (if x1.lwend ≤ x1.lnext then want x1 else (x1, [])) in
             ((s1 with nlogs := put_log x2 s1.nlogs), cmd_append q l i e :: c2))
End

Definition on_frame_def:
  on_frame s src payload =
    case payload of
      (m::t::r) =>
        if ORD m ≠ 78 then (s, [])
        else if ORD t = 1 then on_haves 64 s src r
        else
          (case dec_lid r of
             NONE => (s, [])
           | SOME (l, r1) =>
               (case dec_num r1 of
                  NONE => (s, [])
                | SOME (i, r2) =>
                    (case dec_num r2 of
                       NONE => (s, [])
                     | SOME (a, r3) =>
                         (case dec_num r3 of
                            NONE => (s, [])
                          | SOME (b, r4) =>
                              if ORD t = 2 then on_want s src l i a b
                              else if ORD t = 3 then on_data s src l i a b r4
                              else (s, [])))))
    | _ => (s, [])
End

Definition take_wait_def:
  take_wait s q =
    case ALOOKUP s.nwaits q of
      NONE => (NONE, s)
    | SOME w => (SOME w, (s with nwaits := FILTER (λp. FST p ≠ q) s.nwaits))
End

(* an answer of the store or of the log device: req u32, status, body *)
Definition on_answer_def:
  on_answer s (port:num) (kind:num) r =
    let q = rd_le 4 r in
    let st = (case DROP 4 r of [] => 255 | (c::x) => ORD c) in
    let body = DROP 5 r in
    let (w, s1) = take_wait s q in
      case w of
        NONE => (s1, [])
      | SOME WList => if port = 10 then on_listed s1 (dec_listing 4096 body) else (s1, [])
      | SOME (WCell l) => on_cell s1 l st (DROP 4 body)
      | SOME (WChain l i) => on_chain s1 l i st body
      | SOME (WServe l i off dst) => (s1, on_serve l i off dst st body)
      | SOME (WAppend l i) => on_appended s1 l i st
      | SOME WWrite => if st = 0 ∨ st = 1 then (s1, []) else (say s1 (explode «a store write failed»), [])
End

Definition ns_step_def:
  ns_step s ev =
    case ev of
      (p::k::r) =>
        if ORD p = 0 ∧ ORD k = 1 then
          ((ns0 with nme := TAKE 6 (DROP 20 r)), [cmd_timer])
        else if ORD p = 3 ∧ ORD k = 2 then on_beat s
        else if ORD p = 7 ∧ ORD k = 1 then on_frame s (TAKE 6 r) (DROP 12 r)
        else if ORD p = 5 ∨ ORD p = 10 then on_answer s (ORD p) (ORD k) r
        else (s, [])
    | _ => (s, [])
End
