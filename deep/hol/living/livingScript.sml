(*
  The living display: a compositor and residents that are separate vats.

  One turn function, lturn, is run by every vat of the interface (vat 1 is
  the compositor, vats 2..7 are residents; each learns its role from the
  first message it consumes).  The compositor holds no resident state: a
  resident is another vat, an event for it is a message, and its view
  reaches the screen only as an update message that the compositor admits.

  Routing is the state worker's (hol/liveState): the compositor holds a
  `ws` and changes it only by calling ws_step F.  Surface i is the worker's
  slot (0,i); rewiring it is request 1, admitting a view update is request 2
  (ws_mail: right peer, current epoch, same birth, newer cursor, provider
  granted), revoking or granting a resident is request 5 on its name.  So
  the worker's theorems (wire_replaced_route_never_reappears,
  wire_revoked_provider_stays_silent, ws_resume_exact) are about the board
  the running display draws from.

  Every vat stamps every message it emits with its cut colour (byte 1), the
  highest colour it has consumed (record byte 4).  That is the marker
  protocol of deep/screenshot/hol/sys/vatMarker.

  Messages (vatSys: byte 0 is the destination):
    [d; colour; kind; args...]
    kind 0   config (from 255)        [role; a1; a2; a3]
    kind 1   terminal bytes (255 -> 1) [n; bytes]
             press (1 -> resident)    [surface; epoch; birth; x; y; button]
    kind 2   release / view update    update: [surface; epoch; birth; c0; c1; c2; n; colour; glyphs]
    kind 3   motion, kind 4 key / rewire (resident -> 1: [surface; peer])
    kind 5   attach (1 -> resident: you now draw on this surface)
    kind 7   tick (255 -> clock, feed) [h; m; s]
    kind 8   value (feed -> counter)   [v]
    kind 9   capture marker            (nothing but its colour)
    254      the screen: [254; colour; terminal bytes]
*)
Theory living
Ancestors
  arithmetic list rich_list pair option alist interactionNet liveState display
Libs
  dep_rewrite

(* ---------- bytes ---------- *)

Definition lnth_def:
  lnth (n:num) [] = 0n ∧
  lnth n (x::xs) = if n = 0 then x else lnth (n - 1) xs
End

(* the colour byte a message carries *)
Definition cbyte_def:
  cbyte (cc:num) = MIN cc 255
End

Definition lmsg_def:
  lmsg cc (d:num) (kind:num) args = d :: cbyte cc :: kind :: args
End

(* ---------- surfaces drawn from the worker's board ---------- *)

Datatype:
  geom = <| gid : num; gown : num; gx : num; gy : num; gw : num; gh : num;
            gstamp : num |>
End

(* a view value is [colour; glyphs], rows separated by 10, glyph 0 transparent *)
Definition rows_of_def:
  rows_of acc [] = [REVERSE acc] ∧
  rows_of acc (g::gs) =
    if g = 10 then REVERSE acc :: rows_of [] gs else rows_of ((g:num)::acc) gs
End

Definition cell_of_def:
  cell_of (a:num) (g:num) = if g = 0 then NONE else SOME (g,a)
End

Definition view_of_def:
  view_of (w:num) (v:num list) =
    case v of
      [] => []
    | a::gs => MAP (λrow. MAP (cell_of a) (padr w row)) (rows_of [] gs)
End

Definition vcell_def:
  vcell w (c : num list icell) =
    <| iepoch := c.iepoch; ibirth := c.ibirth; ipeer := c.ipeer;
       icursor := c.icursor; ivalue := OPTION_MAP (view_of w) c.ivalue |>
End

Definition surf_of_def:
  surf_of (net : ((num # num) # num list icell) list) g =
    <| sid := g.gid; owner := g.gown; sx := g.gx; sy := g.gy; sw := g.gw;
       sh := g.gh; ox := 0; oy := 0; stamp := g.gstamp;
       wire := vcell g.gw (board_of net (0, g.gid)) |>
End

(* ---------- the compositor ---------- *)

Datatype:
  comp = <| cwd : num; cht : num;
            geoms : geom list;                 (* top first *)
            wsb : ws;                          (* the routing board: the worker's state *)
            cframe : pixel list list;          (* what is on the screen *)
            cfocus : num option; ccapture : num option;
            cdrag : (num # num # num) option;
            cparse : num list; cclock : num |>
End

Definition scene_of_def:
  scene_of cp = MAP (surf_of cp.wsb.wnet) cp.geoms
End

(* every change of geometry or board goes through here, so the frame follows *)
Definition reframe_def:
  reframe cp (cp2:comp) =
    cp2 with cframe := redraw cp.cwd cp.cht cp.cframe (scene_of cp) (scene_of cp2)
End

(* the only way the compositor changes its board *)
Definition wcall_def:
  wcall cp xs = reframe cp (cp with wsb := FST (ws_step F cp.wsb xs))
End

Definition find_g_def:
  find_g (i:num) [] = NONE ∧
  find_g i (g::gs) = if g.gid = i then SOME g else find_g i gs
End

Definition gmove_def:
  gmove (i:num) x y gs =
    MAP (λg. if g.gid = i then g with <| gx := x; gy := y |> else g) gs
End

Definition graise_def:
  graise (i:num) n gs =
    case find_g i gs of
      NONE => gs
    | SOME g => (g with gstamp := n) :: FILTER (λh. h.gid ≠ i) gs
End

Definition granted_def:
  granted (w:ws) r = SND (law_of w.wlaw r)
End

(* An event on surface i goes to the peer the worker's slot (0,i) names now,
   stamped with that slot's epoch and birth, unless the peer is revoked or is
   the compositor itself.  Coordinates are relative to the surface. *)
Definition lroute_def:
  lroute cc cp (kind:num) (i:num) (x:num) (y:num) (arg:num) =
    case find_g i cp.geoms of
      NONE => []
    | SOME g =>
        case (board_of cp.wsb.wnet (0,i)).ipeer of
          NONE => []
        | SOME r =>
            if r = 1 ∨ ¬granted cp.wsb r then []
            else [lmsg cc r kind [i; (board_of cp.wsb.wnet (0,i)).iepoch;
                                  (board_of cp.wsb.wnet (0,i)).ibirth;
                                  tsub x g.gx; tsub y g.gy; arg]]
End

Definition revoked_of_def:
  revoked_of (w:ws) = MAP FST (FILTER (λ(g,l). ¬SND l) w.wlaw)
End

Definition grant_all_def:
  grant_all cp = FOLDL (λc p. wcall c [5; p; 1]) cp (revoked_of cp.wsb)
End

(* Focus, capture and moving are the display's (deep/hol/display
   handle_event); routing reads the worker's board. *)
Definition lhandle_def:
  lhandle cc cp (Press b x y) =
    (case pix cp.cframe (x,y) of
       NONE => (cp with <| cfocus := NONE; ccapture := NONE; cdrag := NONE |>, [])
     | SOME (i,c) =>
         if b = 2 then
           (case find_g i cp.geoms of
              NONE => (cp, [])
            | SOME g =>
                (reframe cp (cp with <| cfocus := SOME i; cclock := cp.cclock + 1;
                                        cdrag := SOME (i, tsub x g.gx, tsub y g.gy);
                                        geoms := graise i (cp.cclock + 1) cp.geoms |>), []))
         else (cp with <| cfocus := SOME i; ccapture := SOME i |>,
               lroute cc cp 1 i x y b)) ∧
  lhandle cc cp (Motion b x y) =
    (case cp.cdrag of
       SOME (i,dx,dy) =>
         (reframe cp (cp with geoms := gmove i (tsub x dx) (tsub y dy) cp.geoms), [])
     | NONE =>
         case cp.ccapture of
           SOME i => (cp, lroute cc cp 3 i x y b)
         | NONE => (cp, [])) ∧
  lhandle cc cp (Release b x y) =
    (case cp.cdrag of
       SOME d => (cp with cdrag := NONE, [])
     | NONE =>
         case cp.ccapture of
           SOME i => (cp with ccapture := NONE, lroute cc cp 2 i x y b)
         | NONE => (cp, [])) ∧
  lhandle cc cp (Key k) =
    if k = 7 then (grant_all cp, [])
    else
      case cp.cfocus of
        NONE => (cp, [])
      | SOME i =>
          if k = 18 then
            (case (board_of cp.wsb.wnet (0,i)).ipeer of
               NONE => (cp, [])
             | SOME r => if r = 1 then (cp, []) else (wcall cp [5; r; 0], []))
          else if k = 20 then
            (reframe cp (cp with <| cclock := cp.cclock + 1;
                                    geoms := graise i (cp.cclock + 1) cp.geoms |>), [])
          else (cp, lroute cc cp 4 i 0 0 k)
End

Definition lsteps_def:
  lsteps cc cp [] = (cp, []) ∧
  lsteps cc cp (ev::evs) =
    let (c1,o1) = lhandle cc cp ev in
    let (c2,o2) = lsteps cc c1 evs in
      (c2, o1 ++ o2)
End

Definition lfeed_def:
  lfeed cc cp [] = (cp, []) ∧
  lfeed cc cp (b::bs) =
    let (p,evs) = tty_feed cp.cparse b in
    let (c1,o1) = lsteps cc (cp with cparse := p) evs in
    let (c2,o2) = lfeed cc c1 bs in
      (c2, o1 ++ o2)
End

Definition cur_of_def:
  cur_of (c0:num) c1 c2 = c0 + 256 * c1 + 65536 * c2
End

(* a view update from p is the worker's request 2, with p as provider *)
Definition cupdate_def:
  cupdate cp (p:num) args =
    case args of
      i::e::b::c0::c1::c2::n::rest =>
        wcall cp ([2; p; 0; i; e; b; cur_of c0 c1 c2; 1; 0; 1] ++ TAKE n rest)
    | _ => cp
End

(* a rewire from the surface's owner, if granted, is the worker's request 1;
   the new peer is told to attach *)
Definition crewire_def:
  crewire cc cp (p:num) args =
    case args of
      i::peer::_ =>
        (case find_g i cp.geoms of
           NONE => (cp, [])
         | SOME g =>
             if g.gown = p ∧ granted cp.wsb p then
               let cp1 = wcall cp [1; 0; i; 0; 1; peer] in (cp1, lroute cc cp1 5 i 0 0 0)
             else (cp, []))
    | _ => (cp, [])
End

Definition cturn_def:
  cturn cc cp (snd:num) (kind:num) args =
    if snd = 255 ∧ kind = 1 then
      (case args of
         n::bytes => lfeed cc cp (TAKE n bytes)
       | [] => (cp, []))
    else if kind = 2 then (cupdate cp snd args, [])
    else if kind = 4 then crewire cc cp snd args
    else (cp, [])
End

Definition cscreen_def:
  cscreen cc old new =
    let ops = diff_rows 0 old new in
      if NULL ops then [] else [254 :: cbyte cc :: render ops]
End

(* ---------- the interface's layout ---------- *)

val lbl = rhs o concl o EVAL o Term;

Definition lbl_ltitle_def:
  lbl_ltitle = ^(lbl `MAP ORD " living display   left: use   right drag: move   ^R revoke  ^G grant  ^T raise "`)
End
Definition lbl_clock_def:
  lbl_clock = ^(lbl `MAP ORD "  clock  "`)
End
Definition lbl_ticks_def:
  lbl_ticks = ^(lbl `MAP ORD "   ticks "`)
End
Definition lbl_fed_def:
  lbl_fed = ^(lbl `MAP ORD "  fed "`)
End
Definition lbl_feed_def:
  lbl_feed = ^(lbl `MAP ORD "  feed -> res "`)
End
Definition lbl_plus_def:
  lbl_plus = ^(lbl `MAP ORD "  +"`)
End
Definition lbl_sent_def:
  lbl_sent = ^(lbl `MAP ORD "/s   sent "`)
End
Definition lbl_pay_def:
  lbl_pay = ^(lbl `MAP ORD " [ pay "`)
End
Definition lbl_paysent_def:
  lbl_paysent = ^(lbl `MAP ORD " ]  sent "`)
End
Definition lbl_held_def:
  lbl_held = ^(lbl `MAP ORD " held for the world: "`)
End
Definition lbl_released_def:
  lbl_released = ^(lbl `MAP ORD "  released: "`)
End
Definition lbl_lnote_def:
  lbl_lnote = ^(lbl `MAP ORD "  note: a hole"`)
End

(* surfaces, top first: a note with a transparent hole over the pad, the
   clock, the pad (owned by the switch, vat 6, so it may rewire it), the
   feed, the text field, the switch, the title bar *)
Definition geoms0_def:
  geoms0 =
    [<| gid := 6; gown := 0; gx := 30; gy := 4; gw := 18; gh := 4; gstamp := 0 |>;
     <| gid := 1; gown := 0; gx := 2;  gy := 1; gw := 42; gh := 3; gstamp := 0 |>;
     <| gid := 2; gown := 6; gx := 2;  gy := 5; gw := 42; gh := 3; gstamp := 0 |>;
     <| gid := 3; gown := 0; gx := 2;  gy := 9; gw := 46; gh := 3; gstamp := 0 |>;
     <| gid := 4; gown := 0; gx := 2;  gy := 13; gw := 46; gh := 1; gstamp := 0 |>;
     <| gid := 5; gown := 0; gx := 2;  gy := 15; gw := 46; gh := 1; gstamp := 0 |>;
     <| gid := 7; gown := 0; gx := 2;  gy := 17; gw := 46; gh := 1; gstamp := 0 |>;
     <| gid := 8; gown := 0; gx := 2;  gy := 19; gw := 46; gh := 1; gstamp := 0 |>;
     <| gid := 9; gown := 0; gx := 0;  gy := 23; gw := 80; gh := 1; gstamp := 0 |>]
End

(* which resident draws on which surface at start *)
Definition wired_def:
  wired = [(1n,2n); (2,3); (3,4); (4,5); (5,6); (7,8); (8,9)]
End

Definition note_value_def:
  note_value =
    [130] ++ lbl_lnote ++ [10; 32; 32] ++ REPLICATE 14 0 ++ [32; 32; 10; 32; 32] ++
    REPLICATE 14 0 ++ [32; 32; 10]
End

(* surfaces drawn by the compositor itself (peer 1) *)
Definition statics_def:
  statics = [(9n, 238n :: lbl_ltitle); (6, note_value)]
End

Definition boot_calls_def:
  boot_calls =
    MAP (λ(i,p). [1; 0; i; 0; 1; p]) wired ++
    FLAT (MAP (λ(i,v). [[1; 0; i; 0; 1; 1]; [2; 1; 0; i; 1; 0; 1; 1; 0; 1] ++ v]) statics)
End

Definition cconfig_def:
  cconfig cc cp =
    let cp1 = FOLDL wcall cp boot_calls in
      (cp1, FLAT (MAP (λ(i,p). lroute cc cp1 5 i 0 0 0) wired))
End

Definition cinit_def:
  cinit =
    <| cwd := 80; cht := 24; geoms := geoms0; wsb := ws_init;
       cframe := compose 80 24 (MAP (surf_of []) geoms0);
       cfocus := NONE; ccapture := NONE; cdrag := NONE; cparse := []; cclock := 0 |>
End

(* ---------- residents ---------- *)

Datatype:
  rbody = RClock num num num num        (* hours, minutes, seconds, ticks *)
        | RCounter num num num num      (* colour, own id, clicks, fed *)
        | RFeed num num num             (* target vat, step, sent *)
        | RField (num list)             (* text *)
        | RSwitch num num num           (* surface, next peer, current peer *)
        | RTeller num num num           (* amount, gate vat, sent *)
        | RGate num ((num # num list) list) num
                                        (* lax (1: the tooth), held effects, released *)
        | RNone
End

Datatype:
  rst = <| rseq : num; rb : rbody; rsid : num; rep : num; rbi : num |>
End

Definition two_def:
  two (n:num) = [48 + (n DIV 10) MOD 10; 48 + n MOD 10]
End

Definition rvalue_def:
  rvalue (RClock h m s n) =
    [25; 10] ++ lbl_clock ++ two h ++ [58] ++ two m ++ [58] ++ two s ++
    lbl_ticks ++ digits n ++ [10] ∧
  rvalue (RCounter a self c f) =
    [a; 10] ++ lbl_resident ++ digits self ++ lbl_clicks ++ digits c ++
    lbl_fed ++ digits f ++ [10] ∧
  rvalue (RFeed t st n) =
    [94; 10] ++ lbl_feed ++ digits t ++ lbl_plus ++ digits st ++ lbl_sent ++
    digits n ++ [10] ∧
  rvalue (RField txt) = [236] ++ lbl_prompt ++ txt ++ [95] ∧
  rvalue (RSwitch t nxt cur) = [240] ++ lbl_wired ++ digits cur ∧
  rvalue (RTeller a g n) = [28] ++ lbl_pay ++ digits a ++ lbl_paysent ++ digits n ∧
  rvalue (RGate lx h r) =
    [52] ++ lbl_held ++ digits (LENGTH h) ++ lbl_released ++ digits r ∧
  rvalue RNone = []
End

(* a resident's update of its own surface, with its next cursor *)
Definition rupd_def:
  rupd cc (r:rst) body =
    let q = r.rseq + 1 in
    let v = TAKE 50 (rvalue body) in
      (r with <| rseq := q; rb := body |>,
       [lmsg cc 1 2 ([r.rsid; r.rep; r.rbi; q MOD 256; (q DIV 256) MOD 256;
                      (q DIV 65536) MOD 256; LENGTH v] ++ v)])
End

Definition rturn_def:
  rturn cc (r:rst) (snd:num) (kind:num) args =
    let r1 = (if snd = 1 ∧ 1 ≤ kind ∧ kind ≤ 5 then
                r with <| rsid := lnth 0 args; rep := lnth 1 args; rbi := lnth 2 args |>
              else r) in
    case r1.rb of
      RClock h m s n =>
        if snd = 255 ∧ kind = 7 then
          rupd cc r1 (RClock (lnth 0 args) (lnth 1 args) (lnth 2 args) (n + 1))
        else if snd = 1 ∧ kind = 1 then rupd cc r1 (RClock h m s 0)
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RCounter a self c f =>
        if snd = 1 ∧ kind = 1 then rupd cc r1 (RCounter a self (c + 1) f)
        else if kind = 8 then rupd cc r1 (RCounter a self c (f + lnth 0 args))
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RFeed t st n =>
        if snd = 255 ∧ kind = 7 then
          (let (r2,o2) = rupd cc r1 (RFeed t st (n + 1)) in
             (r2, lmsg cc t 8 [st] :: o2))
        else if snd = 1 ∧ kind = 1 then rupd cc r1 (RFeed t ((st + 1) MOD 10) n)
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RField txt =>
        if snd = 1 ∧ kind = 4 then
          rupd cc r1
            (RField (if lnth 5 args = 127 ∨ lnth 5 args = 8 then butlast txt
                     else if 32 ≤ lnth 5 args ∧ lnth 5 args < 127 ∧ LENGTH txt < 30
                     then txt ++ [lnth 5 args] else txt))
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RSwitch t nxt cur =>
        if snd = 1 ∧ kind = 1 then
          (let (r2,o2) = rupd cc r1 (RSwitch t cur nxt) in
             (r2, lmsg cc 1 4 [t; nxt] :: o2))
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RTeller a g n =>
        if snd = 1 ∧ kind = 1 then
          (let (r2,o2) = rupd cc r1 (RTeller a g (n + 1)) in
             (r2, lmsg cc g 10 [a; (n + 1) MOD 256] :: o2))
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RGate lx h rl =>
        if kind = 10 ∧ snd ≠ 255 ∧ snd ≠ 1 then
          (if lx = 1 then
             (let (r2,o2) = rupd cc r1 (RGate lx h (rl + 1)) in
                (r2, lmsg cc 255 12 (snd :: TAKE 8 args) :: o2))
           else rupd cc r1 (RGate lx (h ++ [(snd, TAKE 8 args)]) rl))
        else if snd = 255 ∧ kind = 11 then
          (let (r2,o2) = rupd cc r1 (RGate lx [] (rl + LENGTH h)) in
             (r2, MAP (λ(u,p). lmsg cc 255 12 (u :: p)) h ++ o2))
        else if snd = 255 ∧ kind = 13 then rupd cc r1 (RGate lx [] rl)
        else if snd = 1 ∧ kind = 5 then rupd cc r1 r1.rb
        else (r1, [])
    | RNone => (r1, [])
End

Definition rinit_def:
  rinit (role:num) a1 a2 a3 =
    <| rseq := 0; rsid := 0; rep := 0; rbi := 0;
       rb := if role = 2 then RClock 0 0 0 0
             else if role = 3 then RCounter a1 a2 0 0
             else if role = 4 then RFeed a1 1 0
             else if role = 5 then RField []
             else if role = 6 then RSwitch a1 a2 a3
             else if role = 7 then RTeller a1 a2 0
             else if role = 8 then RGate a1 [] 0
             else RNone |>
End

(* ---------- the one turn function ---------- *)

Datatype:
  lst = <| lcc : num; lrole : num; lcp : comp; lrs : rst |>
End

Definition linit_def:
  linit = <| lcc := 0; lrole := 0; lcp := cinit; lrs := rinit 0 0 0 0 |>
End

Definition lconfig_def:
  lconfig st args =
    if st.lrole ≠ 0 then (st, [])
    else if lnth 0 args = 1 then
      (let (cp1,outs) = cconfig st.lcc st.lcp in
         (st with <| lrole := 1; lcp := cp1 |>,
          outs ++ [254 :: cbyte st.lcc ::
                   (lbl_setup ++ render (diff_rows 0 st.lcp.cframe cp1.cframe))]))
    else if 2 ≤ lnth 0 args ∧ lnth 0 args ≤ 8 then
      (st with <| lrole := lnth 0 args;
                  lrs := rinit (lnth 0 args) (lnth 1 args) (lnth 2 args) (lnth 3 args) |>, [])
    else (st, [])
End

(* One 64-byte record: tag, sender, index (2 bytes), colour, kind, args. *)
Definition lturn_def:
  lturn st (r : num list) =
    let st0 = st with lcc := MAX st.lcc (lnth 4 r) in
    let snd = lnth 1 r in
    let kind = lnth 5 r in
    let args = DROP 6 r in
      if snd = 255 ∧ kind = 0 then lconfig st0 args
      else if st0.lrole = 1 then
        (let (cp1,outs) = cturn st0.lcc st0.lcp snd kind args in
           (st0 with lcp := cp1, outs ++ cscreen st0.lcc st0.lcp.cframe cp1.cframe))
      else if 2 ≤ st0.lrole then
        (let (r1,outs) = rturn st0.lcc st0.lrs snd kind args in
           (st0 with lrs := r1, outs))
      else (st0, [])
End

Definition lturns_def:
  lturns st [] = st ∧
  lturns st (r::rs) = lturns (FST (lturn st r)) rs
End
