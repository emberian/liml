(*
  The display: a scene of surfaces owned by residents, composited by the
  painter's algorithm into a frame, hit-tested, redrawn by damage, with
  pointer and key events routed along wires that are part of the scene.

  Everything here is a pure function on numbers and lists.  dturn is the
  function the display vat runs on every journal record (displayProg turns
  it into CakeML and vatHost makes that program a vat).

  A surface's content is the value of its wire: an interactionNet cell
  (epoch, birth, peer, cursor, value).  The peer is the resident that draws
  on the surface and receives its events at this moment.  A view update is
  an interactionNet response and is admitted by ireceive; a rewire is
  iinstall.  So a click on the same cells reaches a different resident
  after a rewire, and the replaced resident's late updates are refused.

  Theorems (statements are at the end of each section):
    compose_top, top_visible      the painted frame is the visible-surface
                                  specification, cell by cell
    redraw_compose                redraw by damage equals a full redraw
    dturn_inv                     in every reachable state the frame held
                                  for incremental redraw is the full
                                  composition of the current scene
    press_reaches_visible         a press is delivered to the peer of the
                                  surface whose cell is visible there
    rewired_route_never_reappears, revoked_stays_silent
                                  routing respects rewiring and revocation
                                  across any later turns
    screen_follows                a terminal that applies the emitted cell
                                  writes shows exactly the frame
*)
Theory display
Ancestors
  arithmetic list rich_list pair option alist string interactionNet
Libs
  dep_rewrite

(* ---------- cells, views, surfaces ---------- *)

Type cell = “:num # num”                (* glyph byte, colour attribute *)
Type pixel = “:(num # cell) option”     (* surface id that painted it, cell *)
Type view = “:cell option list list”    (* rows; NONE is transparent *)

Datatype:
  surface = <| sid : num; owner : num;
               sx : num; sy : num; sw : num; sh : num;   (* window on screen *)
               ox : num; oy : num;                       (* scroll into the view *)
               stamp : num;
               wire : view icell |>
End

Definition cnth_def:
  cnth [] (n:num) = NONE ∧
  cnth (x::xs) n = if n = 0 then SOME x else cnth xs (n - 1)
End

Definition in_rect_def:
  in_rect (x:num,y:num,w:num,h:num) (px,py) ⇔
    x ≤ px ∧ px < x + w ∧ y ≤ py ∧ py < y + h
End

Definition rect_of_def:
  rect_of s = (s.sx, s.sy, s.sw, s.sh)
End

(* the cell surface s shows at screen position p, if any: clipped to the
   window, scrolled, and transparent where the view has no cell *)
Definition tile_def:
  tile s (px,py) =
    if in_rect (rect_of s) (px,py) then
      case s.wire.ivalue of
        NONE => NONE
      | SOME rows =>
          case cnth rows (py - s.sy + s.oy) of
            NONE => NONE
          | SOME row =>
              case cnth row (px - s.sx + s.ox) of
                NONE => NONE
              | SOME c => c
    else NONE
End

(* ---------- the specification: which surface is visible at a point ---------- *)

(* The scene lists surfaces from the top down.  Surface s shows cell c at p
   when it has a cell there and every surface above it is transparent or
   absent there. *)
Definition visible_def:
  visible surfs p s c ⇔
    ∃above below. surfs = above ++ s::below ∧ tile s p = SOME c ∧
                  EVERY (λt. tile t p = NONE) above
End

(* top-down search: the hit test *)
Definition top_at_def:
  top_at [] p = NONE ∧
  top_at (s::rest) p =
    case tile s p of
      SOME c => SOME (s.sid, c)
    | NONE => top_at rest p
End

(* ---------- the compositor: painter's algorithm, bottom surface first ---------- *)

Definition blit_row_def:
  blit_row s py px [] = [] ∧
  blit_row s py px (c::cs) =
    (case tile s (px,py) of
       SOME c' => SOME (s.sid, c')
     | NONE => c) :: blit_row s py (px + 1) cs
End

Definition blit_rows_def:
  blit_rows s py [] = [] ∧
  blit_rows s py (r::rs) =
    (if s.sy ≤ py ∧ py < s.sy + s.sh then blit_row s py 0 r else r) ::
    blit_rows s (py + 1) rs
End

Definition blit_def:
  blit s (fr : pixel list list) = blit_rows s 0 fr
End

Definition blank_def:
  blank w h = REPLICATE h (REPLICATE w (NONE : pixel))
End

Definition compose_def:
  compose w h surfs = FOLDR blit (blank w h) surfs
End

Definition wf_def:
  wf w h (fr : pixel list list) ⇔ LENGTH fr = h ∧ EVERY (λr. LENGTH r = w) fr
End

Theorem cnth_EL:
  ∀l n. n < LENGTH l ⇒ cnth l n = SOME (EL n l)
Proof
  Induct >> rw[cnth_def] >> Cases_on `n` >> gvs[]
QED

Theorem blit_row_LENGTH[simp]:
  ∀row px. LENGTH (blit_row s py px row) = LENGTH row
Proof
  Induct >> rw[blit_row_def]
QED

Theorem blit_row_EL_gen[local]:
  ∀row px i k. i < LENGTH row ∧ k = px + i ⇒
    EL i (blit_row s py px row) =
      case tile s (k,py) of
        SOME c => SOME (s.sid, c)
      | NONE => EL i row
Proof
  Induct >> simp[blit_row_def] >> rpt gen_tac >> Cases_on `i` >> simp[] >>
  strip_tac >> first_x_assum irule >> simp[]
QED

Theorem blit_row_EL:
  ∀row px i. i < LENGTH row ⇒
    EL i (blit_row s py px row) =
      case tile s (px + i,py) of
        SOME c => SOME (s.sid, c)
      | NONE => EL i row
Proof
  rw[] >> irule blit_row_EL_gen >> simp[]
QED

Theorem blit_rows_LENGTH[simp]:
  ∀fr py. LENGTH (blit_rows s py fr) = LENGTH fr
Proof
  Induct >> rw[blit_rows_def]
QED

Theorem blit_rows_EL_gen[local]:
  ∀fr py j k. j < LENGTH fr ∧ k = py + j ⇒
    EL j (blit_rows s py fr) =
      if s.sy ≤ k ∧ k < s.sy + s.sh
      then blit_row s k 0 (EL j fr) else EL j fr
Proof
  Induct >> simp[blit_rows_def] >> rpt gen_tac >> Cases_on `j` >> simp[] >>
  strip_tac >> first_x_assum (qspecl_then [`py + 1`,`n`,`py + SUC n`] mp_tac) >>
  simp[]
QED

Theorem blit_rows_EL:
  ∀fr py j. j < LENGTH fr ⇒
    EL j (blit_rows s py fr) =
      if s.sy ≤ py + j ∧ py + j < s.sy + s.sh
      then blit_row s (py + j) 0 (EL j fr) else EL j fr
Proof
  rpt strip_tac >> irule blit_rows_EL_gen >> simp[]
QED

Theorem tile_out:
  ¬in_rect (rect_of s) p ⇒ tile s p = NONE
Proof
  Cases_on `p` >> rw[tile_def]
QED

Theorem blit_EL:
  j < LENGTH fr ∧ i < LENGTH (EL j fr) ⇒
  EL i (EL j (blit s fr)) =
    case tile s (i,j) of
      SOME c => SOME (s.sid, c)
    | NONE => EL i (EL j fr)
Proof
  rw[blit_def, blit_rows_EL, blit_row_EL] >>
  `tile s (i,j) = NONE` by (irule tile_out >> simp[rect_of_def, in_rect_def]) >>
  simp[]
QED

Theorem wf_blit:
  wf w h fr ⇒ wf w h (blit s fr)
Proof
  rw[wf_def, blit_def, EVERY_EL] >> gvs[blit_rows_EL] >> rw[]
QED

Theorem wf_blank:
  wf w h (blank w h)
Proof
  rw[wf_def, blank_def, EVERY_EL, EL_REPLICATE]
QED

Theorem wf_compose:
  ∀surfs. wf w h (compose w h surfs)
Proof
  Induct >> gvs[compose_def, wf_blank, wf_blit]
QED

(* The frame the painter produces is the top-down search, cell by cell:
   painting whole surfaces bottom-up, each over the last, leaves at every
   screen position the first surface from the top that has a cell there. *)
Theorem compose_top:
  ∀surfs x y. x < w ∧ y < h ⇒
    EL x (EL y (compose w h surfs)) = top_at surfs (x,y)
Proof
  Induct >> rw[]
  >- simp[compose_def, blank_def, EL_REPLICATE, top_at_def] >>
  `wf w h (compose w h surfs)` by simp[wf_compose] >>
  gvs[wf_def, EVERY_EL] >>
  simp[compose_def, top_at_def] >>
  simp[GSYM compose_def] >>
  DEP_REWRITE_TAC[blit_EL] >> simp[] >>
  CASE_TAC >> simp[]
QED

(* ... and the top-down search is the visibility specification. *)
Theorem visible_nil[simp]:
  ¬visible [] p s c
Proof
  simp[visible_def]
QED

Theorem visible_cons:
  visible (h::surfs) p s c ⇔
    (tile h p = SOME c ∧ s = h) ∨ (tile h p = NONE ∧ visible surfs p s c)
Proof
  simp[visible_def] >> eq_tac >> strip_tac
  >- (Cases_on `above` >> gvs[] >> metis_tac[])
  >- (qexistsl_tac [`[]`,`surfs`] >> simp[])
  >- (qexistsl_tac [`h::above`,`below`] >> simp[])
QED

Theorem top_visible:
  ∀surfs p i c.
    top_at surfs p = SOME (i,c) ⇔ ∃s. visible surfs p s c ∧ s.sid = i
Proof
  Induct >> simp[top_at_def, visible_cons] >> rpt gen_tac >>
  Cases_on `tile h p` >> simp[] >> metis_tac[]
QED

Theorem top_none:
  ∀surfs p. top_at surfs p = NONE ⇔ EVERY (λt. tile t p = NONE) surfs
Proof
  Induct >> rw[top_at_def] >> CASE_TAC >> simp[]
QED

(* The painted frame against the specification, with clipping, scrolling,
   transparency and occlusion all inside `visible`. *)
Theorem compose_visible:
  x < w ∧ y < h ⇒
  (EL x (EL y (compose w h surfs)) = SOME (i,c) ⇔
   ∃s. visible surfs (x,y) s c ∧ s.sid = i)
Proof
  rw[compose_top, top_visible]
QED

(* reading the frame *)
Definition pix_def:
  pix (fr : pixel list list) (x,y) =
    case cnth fr y of
      NONE => NONE
    | SOME row => case cnth row x of NONE => NONE | SOME p => p
End

Theorem pix_EL:
  wf w h fr ∧ x < w ∧ y < h ⇒ pix fr (x,y) = EL x (EL y fr)
Proof
  rw[wf_def, pix_def, EVERY_EL] >> simp[cnth_EL]
QED

(* ---------- damage ---------- *)

Definition in_rects_def:
  in_rects rs p = EXISTS (λr. in_rect r p) rs
End

Definition changed_def:
  changed (old : surface list) new = FILTER (λs. ¬MEM s new) old
End

Definition common_def:
  common (old : surface list) new = FILTER (λs. MEM s new) old
End

(* The rectangles outside which the two scenes look the same.  A surface
   that is not in both scenes unchanged damages its rectangle (its old one
   and its new one when it moved).  If the unchanged surfaces are not in
   the same order the whole screen is damaged. *)
Definition damage_def:
  damage w h old new =
    if common old new = common new old then
      MAP rect_of (changed old new ++ changed new old)
    else [(0,0,w,h)]
End

Theorem top_at_filter:
  ∀l. (∀s. MEM s l ∧ ¬P s ⇒ tile s p = NONE) ⇒
      top_at (FILTER P l) p = top_at l p
Proof
  Induct >> rw[top_at_def] >> gvs[] >>
  `tile h p = NONE` by metis_tac[] >> simp[]
QED

Theorem top_at_common:
  EVERY (λr. ¬in_rect r p) (MAP rect_of (changed old new)) ⇒
  top_at (common old new) p = top_at old p
Proof
  rw[common_def] >> irule top_at_filter >> rw[] >> irule tile_out >>
  gvs[EVERY_MEM, MEM_MAP, changed_def, MEM_FILTER, PULL_EXISTS]
QED

Theorem damage_sound:
  x < w ∧ y < h ∧ ¬in_rects (damage w h old new) (x,y) ⇒
  top_at old (x,y) = top_at new (x,y)
Proof
  rw[damage_def, in_rects_def]
  >- (`EVERY (λr. ¬in_rect r (x,y)) (MAP rect_of (changed old new)) ∧
       EVERY (λr. ¬in_rect r (x,y)) (MAP rect_of (changed new old))`
        by gvs[EVERY_MEM] >>
      imp_res_tac top_at_common >> metis_tac[])
  >- gvs[in_rect_def]
QED

Definition patch_row_def:
  patch_row rs surfs py px [] = [] ∧
  patch_row rs surfs py px (c::cs) =
    (if in_rects rs (px,py) then top_at surfs (px,py) else c) ::
    patch_row rs surfs py (px + 1) cs
End

Definition patch_rows_def:
  patch_rows rs surfs py [] = [] ∧
  patch_rows rs surfs py (r::rest) =
    patch_row rs surfs py 0 r :: patch_rows rs surfs (py + 1) rest
End

(* recompute only the cells inside the damage *)
Definition redraw_def:
  redraw w h (fr : pixel list list) old new =
    patch_rows (damage w h old new) new 0 fr
End

Theorem patch_row_LENGTH[simp]:
  ∀row px. LENGTH (patch_row rs surfs py px row) = LENGTH row
Proof
  Induct >> rw[patch_row_def]
QED

Theorem patch_row_EL_gen[local]:
  ∀row px i k. i < LENGTH row ∧ k = px + i ⇒
    EL i (patch_row rs surfs py px row) =
      if in_rects rs (k,py) then top_at surfs (k,py) else EL i row
Proof
  Induct >> simp[patch_row_def] >> rpt gen_tac >> Cases_on `i` >> simp[] >>
  strip_tac >> first_x_assum (qspecl_then [`px + 1`,`n`,`px + SUC n`] mp_tac) >>
  simp[]
QED

Theorem patch_row_EL:
  ∀row px i. i < LENGTH row ⇒
    EL i (patch_row rs surfs py px row) =
      if in_rects rs (px + i,py) then top_at surfs (px + i,py) else EL i row
Proof
  rpt strip_tac >> irule patch_row_EL_gen >> simp[]
QED

Theorem patch_rows_LENGTH[simp]:
  ∀fr py. LENGTH (patch_rows rs surfs py fr) = LENGTH fr
Proof
  Induct >> rw[patch_rows_def]
QED

Theorem patch_rows_EL_gen[local]:
  ∀fr py j k. j < LENGTH fr ∧ k = py + j ⇒
    EL j (patch_rows rs surfs py fr) = patch_row rs surfs k 0 (EL j fr)
Proof
  Induct >> simp[patch_rows_def] >> rpt gen_tac >> Cases_on `j` >> simp[] >>
  strip_tac >> first_x_assum (qspecl_then [`py + 1`,`n`,`py + SUC n`] mp_tac) >>
  simp[]
QED

Theorem patch_rows_EL:
  ∀fr py j. j < LENGTH fr ⇒
    EL j (patch_rows rs surfs py fr) = patch_row rs surfs (py + j) 0 (EL j fr)
Proof
  rpt strip_tac >> irule patch_rows_EL_gen >> simp[]
QED

(* Incremental redraw equals full redraw: patching the old frame inside
   the damage computed from the two scenes gives the frame the painter
   would produce from the new scene alone. *)
Theorem redraw_compose:
  redraw w h (compose w h old) old new = compose w h new
Proof
  `wf w h (compose w h old) ∧ wf w h (compose w h new)` by simp[wf_compose] >>
  gvs[wf_def, EVERY_EL] >>
  simp[LIST_EQ_REWRITE, redraw_def] >> rw[patch_rows_EL] >>
  simp[patch_row_EL, compose_top] >> rw[] >>
  irule damage_sound >> metis_tac[]
QED

Theorem patch_row_nil:
  ∀row px. patch_row [] surfs py px row = row
Proof
  Induct >> rw[patch_row_def, in_rects_def]
QED

Theorem patch_rows_nil:
  ∀fr py. patch_rows [] surfs py fr = fr
Proof
  Induct >> rw[patch_rows_def, patch_row_nil]
QED

Theorem redraw_same:
  redraw w h fr sc sc = fr
Proof
  `changed sc sc = []` by simp[changed_def, FILTER_EQ_NIL, EVERY_MEM] >>
  simp[redraw_def, damage_def, patch_rows_nil]
QED

(* ---------- what goes to the screen ---------- *)

Definition diff_row_def:
  diff_row (py:num) (px:num) [] (bs : pixel list) = [] ∧
  diff_row py px (a::as) [] = [] ∧
  diff_row py px (a::as) (b::bs) =
    if a = b then diff_row py (px + 1) as bs
    else (px,py,b) :: diff_row py (px + 1) as bs
End

Definition diff_rows_def:
  diff_rows (py:num) [] (bs : pixel list list) = [] ∧
  diff_rows py (a::as) [] = [] ∧
  diff_rows py (a::as) (b::bs) = diff_row py 0 a b ++ diff_rows (py + 1) as bs
End

(* the terminal, as far as this file is concerned: a grid of cells that a
   cell write updates in place *)
Definition put_def:
  put (fr : pixel list list) (x,y,c) =
    if y < LENGTH fr then LUPDATE (LUPDATE c x (EL y fr)) y fr else fr
End

Definition digits_def:
  digits (n:num) = if n < 10 then [48 + n] else digits (n DIV 10) ++ [48 + n MOD 10]
End

(* move the cursor, set the background colour, write the glyph *)
Definition render_op_def:
  render_op (x:num,y:num,p:pixel) =
    let (g,a) = (case p of NONE => (32,0) | SOME (i,c) => c) in
      [27;91] ++ digits (y + 1) ++ [59] ++ digits (x + 1) ++ [72] ++
      [27;91;52;56;59;53;59] ++ digits a ++ [109] ++ [g]
End

Definition render_def:
  render [] = [] ∧
  render (op::ops) = render_op op ++ render ops
End

(* the screen is addressed as vat 254 *)
Definition screen_out_def:
  screen_out old new =
    let ops = diff_rows 0 old new in
      if NULL ops then [] else [254 :: render ops]
End

(* ---------- input: bytes from the terminal ---------- *)

Datatype:
  event = Press num num num        (* button, column, row *)
        | Release num num num
        | Motion num num num
        | Key num
End

Definition nums_def:
  nums acc (cur:num) [] = REVERSE (cur::acc) ∧
  nums acc cur (b::bs) =
    if 48 ≤ b ∧ b < 58 then nums acc (cur * 10 + (b - 48)) bs
    else nums (cur::acc) 0 bs
End

(* an SGR mouse report ESC [ < b ; x ; y M|m *)
Definition mouse_def:
  mouse p (fin:num) =
    case p of
      27::91::60::rest =>
        (case nums [] 0 rest of
           [b;x;y] =>
             if x = 0 ∨ y = 0 ∨ 64 ≤ b then []
             else if fin = 109 then [Release (b MOD 4) (x - 1) (y - 1)]
             else if 32 ≤ b then [Motion (b MOD 4) (x - 1) (y - 1)]
             else [Press (b MOD 4) (x - 1) (y - 1)]
         | _ => [])
    | _ => []
End

(* one byte into the parser: the bytes of an unfinished escape sequence are
   state, because a sequence can be split across two input records *)
Definition tty_feed_def:
  tty_feed p (b:num) =
    if NULL p then (if b = 27 then ([27],[]) else ([],[Key b]))
    else if b = 77 ∨ b = 109 then ([], mouse p b)
    else if (48 ≤ b ∧ b < 60) ∨ b = 91 ∨ b = 60 then
      (if LENGTH p < 24 then (p ++ [b], []) else ([],[]))
    else if p = [27;91] then ([],[Key (1000 + b)])
    else if b = 27 then ([27],[])
    else ([],[Key b])
End

(* ---------- residents and messages ---------- *)

(* compositor to resident: kind, surface, epoch, birth, x, y, argument
   kind 1 press, 2 release, 3 motion, 4 key, 5 attach (you are now wired
   to this surface: send your view) *)
Datatype:
  rmsg = Ev num num num num num num num
End

(* resident to compositor *)
Datatype:
  cmsg = Upd num num num num view     (* surface, epoch, birth, cursor, view *)
       | Rew num num                  (* surface, new peer *)
End

(* the built-in residents; an external vat speaks the same messages *)
Datatype:
  resident = Counter num num          (* colour, clicks *)
           | Switch num num num       (* surface it rewires, next peer, current peer *)
           | Field (num list)         (* text *)
           | Still
End

Datatype:
  rstate = <| seq : num; body : resident |>
End

Definition padr_def:
  padr (n:num) (l : num list) = TAKE n (l ++ REPLICATE n 32)
End

Definition row_of_def:
  row_of (a:num) (n:num) l = MAP (λc. SOME (c,a)) (padr n l)
End

Definition butlast_def:
  butlast [] = [] ∧
  butlast [x] = [] ∧
  butlast (x::y::r) = x :: butlast (y::r)
End

val lbl = rhs o concl o EVAL o Term;

Definition lbl_resident_def:
  lbl_resident = ^(lbl `MAP ORD "  res "`)
End
Definition lbl_clicks_def:
  lbl_clicks = ^(lbl `MAP ORD "  clicks "`)
End
Definition lbl_wired_def:
  lbl_wired = ^(lbl `MAP ORD " [ rewire the pad ]  now: resident "`)
End
Definition lbl_prompt_def:
  lbl_prompt = ^(lbl `MAP ORD " type> "`)
End

Definition res_view_def:
  res_view (self:num) (Counter a n) =
    [row_of a 28 [];
     row_of a 28 (lbl_resident ++ digits self ++ lbl_clicks ++ digits n);
     row_of a 28 []] ∧
  res_view self (Switch t nxt cur) = [row_of 240 40 (lbl_wired ++ digits cur)] ∧
  res_view self (Field txt) = [row_of 236 40 (lbl_prompt ++ txt ++ [95])] ∧
  res_view self Still = []
End

Definition res_step_def:
  res_step (self:num) r (Ev kind sid e bi (x:num) (y:num) arg) =
    case r.body of
      Still => (r, [])
    | Counter a n =>
        if kind = 1 ∨ kind = 5 then
          let body = Counter a (if kind = 1 then n + 1 else n) in
            (<| seq := r.seq + 1; body := body |>,
             [Upd sid e bi (r.seq + 1) (res_view self body)])
        else (r, [])
    | Switch t nxt cur =>
        if kind = 1 then
          let body = Switch t cur nxt in
            (<| seq := r.seq + 1; body := body |>,
             [Rew t nxt; Upd sid e bi (r.seq + 1) (res_view self body)])
        else if kind = 5 then
          (r with seq := r.seq + 1, [Upd sid e bi (r.seq + 1) (res_view self r.body)])
        else (r, [])
    | Field txt =>
        if kind = 4 ∨ kind = 5 then
          let txt2 = (if kind = 5 then txt
                      else if arg = 127 ∨ arg = 8 then butlast txt
                      else if 32 ≤ arg ∧ arg < 127 ∧ LENGTH txt < 30 then txt ++ [arg]
                      else txt) in
            (<| seq := r.seq + 1; body := Field txt2 |>,
             [Upd sid e bi (r.seq + 1) (res_view self (Field txt2))])
        else (r, [])
End

(* ---------- the display state ---------- *)

Datatype:
  disp = <| wd : num; ht : num;
            scene : surface list;            (* top first *)
            frame : pixel list list;         (* what is on the screen *)
            revoked : num list;
            focus : num option;              (* surface that gets keys *)
            capture : num option;            (* surface that gets the pointer until release *)
            drag : (num # num # num) option; (* surface being moved, grab offset *)
            parse : num list;                (* unfinished escape sequence *)
            clock : num;
            res : (num # rstate) list;       (* built-in residents by id *)
            pending : (num # rmsg) list |>   (* deliveries not yet made *)
End

(* subtraction that stops at zero *)
Definition tsub_def:
  tsub (a:num) b = if b ≤ a then a - b else 0
End

Definition find_s_def:
  find_s (i:num) [] = NONE ∧
  find_s i (s::rest) = if s.sid = i then SOME s else find_s i rest
End

Definition aset_def:
  aset (k:num) v [] = [(k,v)] ∧
  aset k v ((k',v')::rest) = if k = k' then (k,v)::rest else (k',v') :: aset k v rest
End

(* every change of the scene goes through here, so the frame follows *)
Definition set_scene_def:
  set_scene st sc =
    st with <| scene := sc; frame := redraw st.wd st.ht st.frame st.scene sc |>
End

Definition move_s_def:
  move_s (i:num) x y sc =
    MAP (λs. if s.sid = i then s with <| sx := x; sy := y |> else s) sc
End

Definition raise_s_def:
  raise_s (i:num) stamp sc =
    case find_s i sc of
      NONE => sc
    | SOME s => (s with stamp := stamp) :: FILTER (λt. t.sid ≠ i) sc
End

Definition receive_s_def:
  receive_s ok sender (i:num) e bi cur v sc =
    MAP (λs. if s.sid = i then
               s with wire := ireceive ok s.wire
                                (IResponse (IRoute sender 0 i e bi) cur (SOME v))
             else s) sc
End

Definition install_s_def:
  install_s (i:num) birth peer sc =
    MAP (λs. if s.sid = i then s with wire := iinstall birth (SOME peer) s.wire
             else s) sc
End

(* An event on surface i goes to the peer its wire names NOW, stamped with
   the wire's epoch and birth; nothing goes to a revoked resident.
   Coordinates are relative to the view. *)
Definition route_def:
  route st (kind:num) (i:num) (x:num) (y:num) (arg:num) =
    case find_s i st.scene of
      NONE => []
    | SOME s =>
        case s.wire.ipeer of
          NONE => []
        | SOME r =>
            if MEM r st.revoked then []
            else [(r, Ev kind i s.wire.iepoch s.wire.ibirth
                         (tsub (x + s.ox) s.sx) (tsub (y + s.oy) s.sy) arg)]
End

(* Focus, capture and delivery:
   - a press is hit-tested against the frame on the screen.  It focuses and
     captures the surface it hits and is delivered to that surface's peer;
     on no surface it clears focus and capture.  Button 2 does not reach a
     resident: it raises the surface and starts moving it.
   - motion and release go to the capturing surface, wherever the pointer
     is and whatever now covers it, through the wire as it is at that
     moment; release ends the capture.
   - a key goes to the focused surface.  Three keys belong to the display:
     ctrl-R revokes the focused surface's peer, ctrl-G clears all
     revocations, ctrl-T raises the focused surface. *)
Definition handle_event_def:
  handle_event st (Press b x y) =
    (case pix st.frame (x,y) of
       NONE => (st with <| focus := NONE; capture := NONE; drag := NONE |>, [])
     | SOME (i,c) =>
         if b = 2 then
           (case find_s i st.scene of
              NONE => (st, [])
            | SOME s =>
                (set_scene (st with <| focus := SOME i; clock := st.clock + 1;
                                       drag := SOME (i, tsub x s.sx, tsub y s.sy) |>)
                   (raise_s i (st.clock + 1) st.scene), []))
         else (st with <| focus := SOME i; capture := SOME i |>, route st 1 i x y b)) ∧
  handle_event st (Motion b x y) =
    (case st.drag of
       SOME (i,dx,dy) => (set_scene st (move_s i (tsub x dx) (tsub y dy) st.scene), [])
     | NONE =>
         case st.capture of
           SOME i => (st, route st 3 i x y b)
         | NONE => (st, [])) ∧
  handle_event st (Release b x y) =
    (case st.drag of
       SOME d => (st with drag := NONE, [])
     | NONE =>
         case st.capture of
           SOME i => (st with capture := NONE, route st 2 i x y b)
         | NONE => (st, [])) ∧
  handle_event st (Key k) =
    if k = 7 then (st with revoked := [], [])
    else
      case st.focus of
        NONE => (st, [])
      | SOME i =>
          if k = 18 then
            (case find_s i st.scene of
               NONE => (st, [])
             | SOME s =>
                 case s.wire.ipeer of
                   NONE => (st, [])
                 | SOME r => (st with revoked := r :: st.revoked, []))
          else if k = 20 then
            (set_scene (st with clock := st.clock + 1)
               (raise_s i (st.clock + 1) st.scene), [])
          else (st, route st 4 i 0 0 k)
End

(* A view update is admitted by the wire (peer, epoch, birth, cursor) and
   only from a sender that is not revoked.  A rewire is accepted from the
   surface's owner or from the console (255); the new peer is asked for
   its view. *)
Definition apply_cmsg_def:
  apply_cmsg st (sender:num) (Upd i e bi cur v) =
    (set_scene st (receive_s (¬MEM sender st.revoked) sender i e bi cur v st.scene), []) ∧
  apply_cmsg st sender (Rew i peer) =
    case find_s i st.scene of
      NONE => (st, [])
    | SOME s =>
        if (s.owner = sender ∨ sender = 255) ∧ ¬MEM sender st.revoked then
          let st1 = set_scene (st with clock := st.clock + 1)
                      (install_s i (st.clock + 1) peer st.scene) in
            (st1, route st1 5 i 0 0 0)
        else (st, [])
End

Definition apply_all_def:
  apply_all st (sender:num) [] = (st, []) ∧
  apply_all st sender (cm::rest) =
    let (s1,d1) = apply_cmsg st sender cm in
    let (s2,d2) = apply_all s1 sender rest in
      (s2, d1 ++ d2)
End

Definition enc_ev_def:
  enc_ev (dest:num) (Ev kind i e bi x y arg) = [dest; kind; i; e; bi; x; y; arg]
End

(* Deliver in order.  A built-in resident reacts at once and its replies
   are applied before the next delivery; a delivery to any other id is
   emitted as a message.  Nothing is delivered to a resident that is
   revoked at the moment of delivery.  What is left when the fuel runs out
   stays pending for the next turn. *)
Definition drain_def:
  drain 0 st q = (st with pending := q, []) ∧
  drain (SUC n) st [] = (st with pending := [], []) ∧
  drain (SUC n) st ((dest,m)::q) =
    if MEM dest st.revoked then drain n st q
    else
      case ALOOKUP st.res dest of
        NONE => (let (st2,outs) = drain n st q in (st2, enc_ev dest m :: outs))
      | SOME r =>
          let (r2,cms) = res_step dest r m in
          let (st1,dl) = apply_all (st with res := aset dest r2 st.res) dest cms in
            drain n st1 (q ++ dl)
End

Definition settle_def:
  settle (st,dl) = drain 64 st (st.pending ++ dl)
End

Definition step_events_def:
  step_events st [] = (st, []) ∧
  step_events st (ev::evs) =
    let (s1,o1) = settle (handle_event st ev) in
    let (s2,o2) = step_events s1 evs in
      (s2, o1 ++ o2)
End

Definition feed_bytes_def:
  feed_bytes st [] = (st, []) ∧
  feed_bytes st (b::bs) =
    let (p,evs) = tty_feed st.parse b in
    let (s1,o1) = step_events (st with parse := p) evs in
    let (s2,o2) = feed_bytes s1 bs in
      (s2, o1 ++ o2)
End

(* One journal record: tag, sender, index (2 bytes), then the payload.
     from the console (255):  1; n; n terminal bytes
     from a resident:         2; surface; epoch; birth; cursor; colour; n; n glyphs
                              4; surface; new peer
   The messages come out in order, the screen patch last. *)
Definition dturn_body_def:
  dturn_body st (rcd : num list) =
    case rcd of
      tag::sender::i0::i1::kind::rest =>
        if sender = 255 ∧ kind = 1 then
          (case rest of
             n::bytes => feed_bytes st (TAKE n bytes)
           | [] => (st, []))
        else if kind = 2 then
          (case rest of
             i::e::bi::cur::a::n::glyphs =>
               settle (apply_cmsg st sender
                         (Upd i e bi cur [MAP (λc. SOME (c,a)) (TAKE n glyphs)]))
           | _ => (st, []))
        else if kind = 4 then
          (case rest of
             i::peer::more => settle (apply_cmsg st sender (Rew i peer))
           | _ => (st, []))
        else (st, [])
    | _ => (st, [])
End

Definition dturn_def:
  dturn st rcd =
    let (st1,outs) = dturn_body st rcd in
      (st1, outs ++ screen_out st.frame st1.frame)
End

(* ---------- the initial scene ---------- *)

Definition wire0_def:
  wire0 peer (v : view) =
    <| iepoch := 0; ibirth := 0; ipeer := SOME peer; icursor := NONE;
       ivalue := SOME v |>
End

Definition surf0_def:
  surf0 i own x y w h peer v =
    <| sid := i; owner := own; sx := x; sy := y; sw := w; sh := h;
       ox := 0; oy := 0; stamp := 0; wire := wire0 peer v |>
End

Definition lbl_title_def:
  lbl_title = ^(lbl `MAP ORD " live image display    left click: use   right drag: move   ^R revoke   ^G grant   ^T raise"`)
End
Definition lbl_note_def:
  lbl_note = ^(lbl `MAP ORD "  note"`)
End

(* a frame with a hole in the middle: the hole is transparent, so a click
   through it reaches whatever is below *)
Definition note_view_def:
  note_view (a:num) =
    [row_of a 18 lbl_note;
     MAP (λc. SOME (c,a)) [32;32] ++ REPLICATE 14 NONE ++ MAP (λc. SOME (c,a)) [32;32];
     MAP (λc. SOME (c,a)) [32;32] ++ REPLICATE 14 NONE ++ MAP (λc. SOME (c,a)) [32;32];
     row_of a 18 []]
End

Definition res0_def:
  res0 = [(11, <| seq := 0; body := Counter 24 0 |>);
          (12, <| seq := 0; body := Counter 88 0 |>);
          (13, <| seq := 0; body := Switch 1 12 11 |>);
          (14, <| seq := 0; body := Field [] |>);
          (15, <| seq := 0; body := Still |>)]
End

Definition scene0_def:
  scene0 =
    [surf0 4 15 22 3 18 4 15 (note_view 130);
     surf0 1 13 4 2 28 3 11 (res_view 11 (Counter 24 0));
     surf0 2 13 4 7 40 1 13 (res_view 13 (Switch 1 12 11));
     surf0 3 14 4 10 40 1 14 (res_view 14 (Field []));
     surf0 5 15 0 23 80 1 15 [row_of 238 80 lbl_title]]
End

Definition dinit_def:
  dinit =
    <| wd := 80; ht := 24; scene := scene0; frame := compose 80 24 scene0;
       revoked := []; focus := NONE; capture := NONE; drag := NONE;
       parse := []; clock := 0; res := res0; pending := [] |>
End

(* terminal set-up (clear, hide the cursor, white text, report mouse
   presses and drags in SGR form) and the first frame.  It is replayed
   with everything else, which is what sets up a new terminal on resume. *)
Definition lbl_setup_def:
  lbl_setup = ^(lbl `FLAT (MAP (λx. 27 :: MAP ORD x) ["[2J"; "[?25l"; "[38;5;15m"; "[?1002h"; "[?1006h"])`)
End

Definition dboot_def:
  dboot = [254 :: (lbl_setup ++ render (diff_rows 0 (blank 80 24) dinit.frame))]
End

(* the run of the display on a journal *)
Definition dturns_def:
  dturns st [] = st ∧
  dturns st (r::rs) = dturns (FST (dturn st r)) rs
End

(* ---------- the frame is always the composition of the scene ---------- *)

Definition inv_def:
  inv st ⇔
    st.frame = compose st.wd st.ht st.scene ∧
    ALL_DISTINCT (MAP (λs. s.sid) st.scene)
End

Definition same_screen_def:
  same_screen st st' ⇔ st'.wd = st.wd ∧ st'.ht = st.ht
End

Theorem sids_move_s[simp]:
  MAP (λs. s.sid) (move_s i x y sc) = MAP (λs. s.sid) sc
Proof
  rw[move_s_def, MAP_MAP_o, MAP_EQ_f] >> rw[]
QED

Theorem sids_receive_s[simp]:
  MAP (λs. s.sid) (receive_s ok sender i e bi cur v sc) = MAP (λs. s.sid) sc
Proof
  rw[receive_s_def, MAP_MAP_o, MAP_EQ_f] >> rw[]
QED

Theorem sids_install_s[simp]:
  MAP (λs. s.sid) (install_s i birth peer sc) = MAP (λs. s.sid) sc
Proof
  rw[install_s_def, MAP_MAP_o, MAP_EQ_f] >> rw[]
QED

Theorem find_s_MEM:
  ∀sc i s. find_s i sc = SOME s ⇒ MEM s sc ∧ s.sid = i
Proof
  Induct >> rw[find_s_def] >> gvs[] >> metis_tac[]
QED

Theorem distinct_map_filter[local]:
  ∀l. ALL_DISTINCT (MAP f l) ⇒ ALL_DISTINCT (MAP f (FILTER P l))
Proof
  Induct >> rw[] >> gvs[MEM_MAP, MEM_FILTER] >> metis_tac[]
QED

Theorem sids_raise_s:
  ALL_DISTINCT (MAP (λs. s.sid) sc) ⇒
  ALL_DISTINCT (MAP (λs. s.sid) (raise_s i stamp sc))
Proof
  rw[raise_s_def] >> CASE_TAC >> simp[distinct_map_filter] >>
  imp_res_tac find_s_MEM >> gvs[MEM_MAP, MEM_FILTER]
QED

Theorem inv_set_scene:
  inv st ∧ ALL_DISTINCT (MAP (λs. s.sid) sc) ⇒ inv (set_scene st sc)
Proof
  rw[inv_def, set_scene_def, redraw_compose]
QED

Theorem inv_fields:
  inv st ∧ st'.frame = st.frame ∧ st'.scene = st.scene ∧ st'.wd = st.wd ∧
  st'.ht = st.ht ⇒ inv st'
Proof
  rw[inv_def]
QED

Theorem handle_event_inv:
  inv st ∧ handle_event st ev = (st',dl) ⇒ inv st' ∧ same_screen st st'
Proof
  Cases_on `ev` >>
  rw[handle_event_def, same_screen_def] >>
  gvs[AllCaseEqs(), set_scene_def] >>
  TRY (irule inv_fields >> qexists_tac `st` >> simp[] >> NO_TAC) >>
  TRY (PairCases_on `d`) >> gvs[] >>
  TRY (qmatch_goalsub_abbrev_tac `inv (st0 with <| scene := sc; frame := _ |>)` >>
       `inv st0` by (irule inv_fields >> qexists_tac `st` >> simp[Abbr`st0`]) >>
       `ALL_DISTINCT (MAP (λs. s.sid) sc)`
         by (gvs[Abbr`sc`, inv_def] >> TRY (irule sids_raise_s) >> simp[]) >>
       drule_all inv_set_scene >> simp[set_scene_def, Abbr`st0`] >> NO_TAC)
QED

Theorem apply_cmsg_inv:
  inv st ∧ apply_cmsg st sender cm = (st',dl) ⇒ inv st' ∧ same_screen st st'
Proof
  Cases_on `cm` >> rw[apply_cmsg_def, same_screen_def] >>
  gvs[AllCaseEqs(), set_scene_def] >>
  TRY (qmatch_goalsub_abbrev_tac `inv (st0 with <| scene := sc; frame := _ |>)` >>
       `inv st0` by (irule inv_fields >> qexists_tac `st` >> simp[Abbr`st0`]) >>
       `ALL_DISTINCT (MAP (λs. s.sid) sc)` by gvs[Abbr`sc`, inv_def] >>
       drule_all inv_set_scene >> simp[set_scene_def, Abbr`st0`] >> NO_TAC)
QED

Theorem same_screen_refl[simp]:
  same_screen st st
Proof
  simp[same_screen_def]
QED

Theorem same_screen_trans:
  same_screen a b ∧ same_screen b c ⇒ same_screen a c
Proof
  simp[same_screen_def]
QED

Theorem apply_all_inv:
  ∀cms st st' dl.
    inv st ∧ apply_all st sender cms = (st',dl) ⇒ inv st' ∧ same_screen st st'
Proof
  Induct >> simp[apply_all_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  drule_all apply_cmsg_inv >> strip_tac >>
  first_x_assum drule_all >> metis_tac[same_screen_trans]
QED

Theorem drain_inv:
  ∀n st q st' outs.
    inv st ∧ drain n st q = (st',outs) ⇒ inv st' ∧ same_screen st st'
Proof
  ho_match_mp_tac drain_ind >> rpt conj_tac >> rpt gen_tac
  >- (rw[drain_def] >> gvs[same_screen_def] >>
      irule inv_fields >> qexists_tac `st` >> simp[])
  >- (rw[drain_def] >> gvs[same_screen_def] >>
      irule inv_fields >> qexists_tac `st` >> simp[]) >>
  strip_tac >> rpt gen_tac >> simp[Once drain_def] >>
  IF_CASES_TAC >> gvs[] >>
  CASE_TAC >> gvs[]
  >- (strip_tac >> rpt (pairarg_tac >> gvs[])) >>
  strip_tac >> rpt (pairarg_tac >> gvs[]) >>
  qmatch_asmsub_abbrev_tac `apply_all st0` >>
  `inv st0 ∧ same_screen st st0`
    by (simp[same_screen_def, Abbr`st0`] >> irule inv_fields >>
        qexists_tac `st` >> simp[]) >>
  drule_all apply_all_inv >> strip_tac >>
  first_x_assum drule_all >> metis_tac[same_screen_trans]
QED

Theorem settle_inv:
  inv st ∧ settle (st,dl) = (st',outs) ⇒ inv st' ∧ same_screen st st'
Proof
  rw[settle_def] >> drule_all drain_inv >> simp[]
QED

Theorem step_events_inv:
  ∀evs st st' outs.
    inv st ∧ step_events st evs = (st',outs) ⇒ inv st' ∧ same_screen st st'
Proof
  Induct >> simp[step_events_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  Cases_on `handle_event st h` >>
  drule_all handle_event_inv >> strip_tac >>
  gvs[] >> drule_all settle_inv >> strip_tac >>
  first_x_assum drule_all >> metis_tac[same_screen_trans]
QED

Theorem feed_bytes_inv:
  ∀bs st st' outs.
    inv st ∧ feed_bytes st bs = (st',outs) ⇒ inv st' ∧ same_screen st st'
Proof
  Induct >> simp[feed_bytes_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  qmatch_asmsub_abbrev_tac `step_events st0` >>
  `inv st0 ∧ same_screen st st0`
    by (simp[same_screen_def, Abbr`st0`] >> irule inv_fields >>
        qexists_tac `st` >> simp[]) >>
  drule_all step_events_inv >> strip_tac >>
  first_x_assum drule_all >> metis_tac[same_screen_trans]
QED

Theorem dturn_body_inv:
  inv st ∧ dturn_body st rcd = (st',outs) ⇒ inv st' ∧ same_screen st st'
Proof
  simp[dturn_body_def] >> strip_tac >> gvs[AllCaseEqs()] >>
  TRY (drule_all feed_bytes_inv >> simp[] >> NO_TAC) >>
  qmatch_asmsub_abbrev_tac `settle (apply_cmsg st sender cm)` >>
  Cases_on `apply_cmsg st sender cm` >>
  drule_all apply_cmsg_inv >> strip_tac >> gvs[] >>
  drule_all settle_inv >> metis_tac[same_screen_trans]
QED

(* The incremental state never drifts: after any journal, the frame the
   display holds (and patches, and hit-tests against) is the painter's
   composition of the scene it has reached. *)
Theorem dturn_inv:
  inv st ⇒ inv (FST (dturn st rcd))
Proof
  rw[dturn_def] >> pairarg_tac >> gvs[] >> drule_all dturn_body_inv >> simp[]
QED

Theorem dinit_inv:
  inv dinit
Proof
  simp[inv_def, dinit_def] >> EVAL_TAC
QED

Theorem dturns_inv:
  ∀J st. inv st ⇒ inv (dturns st J)
Proof
  Induct >> rw[dturns_def] >> metis_tac[dturn_inv]
QED

Theorem reachable_frame:
  (dturns dinit J).frame =
  compose (dturns dinit J).wd (dturns dinit J).ht (dturns dinit J).scene
Proof
  metis_tac[dturns_inv, dinit_inv, inv_def]
QED

(* ---------- hit-testing is the inverse of compositing ---------- *)

Theorem find_s_distinct:
  ∀sc s. ALL_DISTINCT (MAP (λs. s.sid) sc) ∧ MEM s sc ⇒ find_s s.sid sc = SOME s
Proof
  Induct >> rw[find_s_def] >> gvs[MEM_MAP] >> metis_tac[]
QED

Theorem visible_MEM:
  visible sc p s c ⇒ MEM s sc
Proof
  rw[visible_def] >> simp[]
QED

Theorem visible_unique:
  ∀sc s c s' c'. visible sc p s c ∧ visible sc p s' c' ⇒ s = s' ∧ c = c'
Proof
  Induct >> simp[visible_cons] >> rpt gen_tac >> strip_tac >> gvs[] >>
  metis_tac[]
QED

(* A press (not the move button) inside the screen is delivered to
   resident r exactly when r is the unrevoked peer, at this moment, of the
   surface whose cell is the visible one at that position. *)
Theorem press_reaches_visible:
  inv st ∧ x < st.wd ∧ y < st.ht ∧ b ≠ 2 ⇒
  (MEM r (MAP FST (SND (handle_event st (Press b x y)))) ⇔
   ∃s c. visible st.scene (x,y) s c ∧ s.wire.ipeer = SOME r ∧ ¬MEM r st.revoked)
Proof
  strip_tac >>
  `pix st.frame (x,y) = top_at st.scene (x,y)` by (
    gvs[inv_def] >>
    `wf st.wd st.ht (compose st.wd st.ht st.scene)` by simp[wf_compose] >>
    drule_all pix_EL >> simp[compose_top]) >>
  simp[handle_event_def] >>
  Cases_on `top_at st.scene (x,y)` >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `top_at st.scene (x,y) = SOME (s.sid,c)` by metis_tac[top_visible] >>
      gvs[]) >>
  rename1 `_ = SOME ic` >> PairCases_on `ic` >> gvs[] >>
  `∃s. visible st.scene (x,y) s (ic1,ic2) ∧ s.sid = ic0` by metis_tac[top_visible] >>
  `find_s s.sid st.scene = SOME s` by (
    irule find_s_distinct >> gvs[inv_def] >> metis_tac[visible_MEM]) >>
  gvs[route_def] >>
  Cases_on `s.wire.ipeer` >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `s' = s` by metis_tac[visible_unique] >> gvs[]) >>
  IF_CASES_TAC >> simp[]
  >- (rw[] >> CCONTR_TAC >> gvs[] >>
      `s' = s` by metis_tac[visible_unique] >> gvs[]) >>
  eq_tac >> rw[]
  >- metis_tac[]
  >- (`s' = s` by metis_tac[visible_unique] >> gvs[])
QED

(* ---------- rewiring: a replaced route never reappears ---------- *)

(* every surface of sc' comes from a surface of sc with the same id and an
   epoch at least as large *)
Definition grows_def:
  grows (sc : surface list) sc' ⇔
    ∀t'. MEM t' sc' ⇒ ∃t. MEM t sc ∧ t.sid = t'.sid ∧ t.wire.iepoch ≤ t'.wire.iepoch
End

Theorem grows_refl[simp]:
  grows sc sc
Proof
  rw[grows_def] >> metis_tac[LESS_EQ_REFL]
QED

Theorem grows_trans:
  grows a b ∧ grows b c ⇒ grows a c
Proof
  rw[grows_def] >> metis_tac[LESS_EQ_TRANS]
QED

Theorem grows_move_s:
  grows sc (move_s i x y sc)
Proof
  rw[grows_def, move_s_def, MEM_MAP] >> qexists_tac `s` >> rw[]
QED

Theorem grows_receive_s:
  grows sc (receive_s ok sender i e bi cur v sc)
Proof
  rw[grows_def, receive_s_def, MEM_MAP] >> qexists_tac `s` >> rw[]
QED

Theorem grows_install_s:
  grows sc (install_s i birth peer sc)
Proof
  rw[grows_def, install_s_def, MEM_MAP] >> qexists_tac `s` >> rw[iinstall_def]
QED

Theorem grows_raise_s:
  grows sc (raise_s i stamp sc)
Proof
  rw[grows_def, raise_s_def] >> Cases_on `find_s i sc` >> gvs[] >>
  TRY (imp_res_tac find_s_MEM >> qexists_tac `x` >> simp[] >> NO_TAC) >>
  gvs[MEM_FILTER] >> metis_tac[LESS_EQ_REFL]
QED

Theorem handle_event_grows:
  handle_event st ev = (st',dl) ⇒ grows st.scene st'.scene
Proof
  Cases_on `ev` >> rw[handle_event_def] >>
  gvs[AllCaseEqs(), set_scene_def, grows_move_s, grows_raise_s] >>
  TRY (PairCases_on `d`) >> gvs[grows_move_s, grows_raise_s]
QED

Theorem apply_cmsg_grows:
  apply_cmsg st sender cm = (st',dl) ⇒ grows st.scene st'.scene
Proof
  Cases_on `cm` >> rw[apply_cmsg_def] >>
  gvs[AllCaseEqs(), set_scene_def, grows_receive_s, grows_install_s]
QED

Theorem apply_all_grows:
  ∀cms st st' dl. apply_all st sender cms = (st',dl) ⇒ grows st.scene st'.scene
Proof
  Induct >> simp[apply_all_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  metis_tac[apply_cmsg_grows, grows_trans]
QED

Theorem drain_grows:
  ∀n st q st' outs. drain n st q = (st',outs) ⇒ grows st.scene st'.scene
Proof
  ho_match_mp_tac drain_ind >> rpt conj_tac >> rpt gen_tac
  >- (rw[drain_def] >> gvs[])
  >- (rw[drain_def] >> gvs[]) >>
  strip_tac >> rpt gen_tac >> simp[Once drain_def] >>
  IF_CASES_TAC >> gvs[] >>
  CASE_TAC >> gvs[]
  >- (strip_tac >> rpt (pairarg_tac >> gvs[])) >>
  strip_tac >> rpt (pairarg_tac >> gvs[]) >>
  drule apply_all_grows >> simp[] >> strip_tac >>
  metis_tac[grows_trans]
QED

Theorem step_events_grows:
  ∀evs st st' outs. step_events st evs = (st',outs) ⇒ grows st.scene st'.scene
Proof
  Induct >> simp[step_events_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  Cases_on `handle_event st h` >> gvs[settle_def] >>
  metis_tac[handle_event_grows, drain_grows, grows_trans]
QED

Theorem feed_bytes_grows:
  ∀bs st st' outs. feed_bytes st bs = (st',outs) ⇒ grows st.scene st'.scene
Proof
  Induct >> simp[feed_bytes_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  drule step_events_grows >> simp[] >> metis_tac[grows_trans]
QED

Theorem dturn_grows:
  grows st.scene (FST (dturn st rcd)).scene
Proof
  simp[dturn_def] >> pairarg_tac >> gvs[dturn_body_def, AllCaseEqs()] >>
  TRY (drule feed_bytes_grows >> simp[] >> NO_TAC) >>
  qmatch_asmsub_abbrev_tac `settle (apply_cmsg st sender cm)` >>
  Cases_on `apply_cmsg st sender cm` >> gvs[settle_def] >>
  metis_tac[apply_cmsg_grows, drain_grows, grows_trans]
QED

Theorem dturns_grows:
  ∀J st. grows st.scene (dturns st J).scene
Proof
  Induct >> rw[dturns_def] >> metis_tac[dturn_grows, grows_trans]
QED

(* an update that the wires refuse changes nothing at all *)
Theorem stale_update_inert:
  EVERY (λs. s.sid = i ⇒ e < s.wire.iepoch) st.scene ⇒
  apply_cmsg st sender (Upd i e bi cur v) = (st, [])
Proof
  rw[apply_cmsg_def] >>
  `receive_s (¬MEM sender st.revoked) sender i e bi cur v st.scene = st.scene` by (
    simp[receive_s_def] >>
    irule (iffRL LIST_EQ_REWRITE) >> rw[EL_MAP] >>
    gvs[EVERY_EL] >> first_x_assum drule >> rw[] >>
    simp[fetch "-" "surface_component_equality", ireceive_def, iadmits_def]) >>
  simp[set_scene_def, redraw_same, fetch "-" "disp_component_equality"]
QED

Theorem rew_fresh:
  find_s i st.scene = SOME s ∧ (s.owner = owner ∨ owner = 255) ∧
  ¬MEM owner st.revoked ∧
  EVERY (λt. t.sid = i ⇒ e ≤ t.wire.iepoch) st.scene ⇒
  EVERY (λt. t.sid = i ⇒ e < t.wire.iepoch)
    (FST (apply_cmsg st owner (Rew i peer))).scene
Proof
  rw[apply_cmsg_def] >>
  gvs[set_scene_def, install_s_def, EVERY_MEM, MEM_MAP, PULL_EXISTS] >>
  rw[] >> gvs[iinstall_def] >>
  first_x_assum (drule_then assume_tac) >> gvs[]
QED

(* After surface i is rewired, no view update stamped with an epoch from
   before the rewire is ever admitted again, whatever the display does in
   between and whoever sends it (including the old peer wired back).
   This is interactionNet's replaced_route_never_reappears, here for the
   display's whole turn function over any later journal. *)
Theorem rewired_route_never_reappears:
  find_s i st.scene = SOME s ∧ (s.owner = owner ∨ owner = 255) ∧
  ¬MEM owner st.revoked ∧
  EVERY (λt. t.sid = i ⇒ e ≤ t.wire.iepoch) st.scene ∧
  st1 = dturns (FST (apply_cmsg st owner (Rew i peer))) later ⇒
  apply_cmsg st1 sender (Upd i e bi cur v) = (st1, [])
Proof
  strip_tac >> irule stale_update_inert >>
  qabbrev_tac `st0 = FST (apply_cmsg st owner (Rew i peer))` >>
  `EVERY (λt. t.sid = i ⇒ e < t.wire.iepoch) st0.scene`
    by (simp[Abbr`st0`] >> irule rew_fresh >> simp[] >> metis_tac[]) >>
  `grows st0.scene st1.scene` by simp[dturns_grows] >>
  gvs[EVERY_MEM, grows_def] >> rw[] >>
  metis_tac[LESS_LESS_EQ_TRANS]
QED

(* ---------- revocation ---------- *)

(* A record that cannot contain the grant key *)
Definition no_grant_def:
  no_grant (rcd : num list) ⇔ ¬MEM 7 (DROP 6 rcd)
End

Definition quiet_def:
  quiet p st st' outs ⇔
    MEM p st'.revoked ∧ ALOOKUP st'.res p = ALOOKUP st.res p ∧
    EVERY (λm. m ≠ [] ∧ HD m ≠ p) outs
End

Theorem quiet_trans:
  quiet p a b o1 ∧ quiet p b c o2 ⇒ quiet p a c (o1 ++ o2)
Proof
  rw[quiet_def]
QED

Theorem handle_event_quiet:
  MEM p st.revoked ∧ ev ≠ Key 7 ∧ handle_event st ev = (st',dl) ⇒
  MEM p st'.revoked ∧ st'.res = st.res
Proof
  Cases_on `ev` >> rw[handle_event_def] >>
  gvs[AllCaseEqs(), set_scene_def] >>
  TRY (PairCases_on `d`) >> gvs[]
QED

Theorem apply_cmsg_quiet:
  MEM p st.revoked ∧ apply_cmsg st sender cm = (st',dl) ⇒
  MEM p st'.revoked ∧ st'.res = st.res
Proof
  Cases_on `cm` >> rw[apply_cmsg_def] >> gvs[AllCaseEqs(), set_scene_def]
QED

Theorem apply_all_quiet:
  ∀cms st st' dl.
    MEM p st.revoked ∧ apply_all st sender cms = (st',dl) ⇒
    MEM p st'.revoked ∧ st'.res = st.res
Proof
  Induct >> simp[apply_all_def] >> rpt gen_tac >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  drule_all apply_cmsg_quiet >> strip_tac >>
  first_x_assum drule_all >> simp[]
QED

Theorem ALOOKUP_aset:
  ∀l k v q. ALOOKUP (aset k v l) q = if q = k then SOME v else ALOOKUP l q
Proof
  Induct >> rw[aset_def] >> PairCases_on `h` >> rw[aset_def] >> gvs[]
QED

Theorem drain_quiet:
  ∀n st q st' outs.
    MEM p st.revoked ∧ drain n st q = (st',outs) ⇒ quiet p st st' outs
Proof
  ho_match_mp_tac drain_ind >> rpt conj_tac >> rpt gen_tac
  >- (rw[drain_def] >> gvs[quiet_def])
  >- (rw[drain_def] >> gvs[quiet_def]) >>
  strip_tac >> rpt gen_tac >> simp[Once drain_def] >>
  IF_CASES_TAC >> gvs[] >>
  CASE_TAC >> gvs[]
  >- (strip_tac >> rpt (pairarg_tac >> gvs[]) >>
      gvs[quiet_def] >> Cases_on `m` >> simp[enc_ev_def] >>
      CCONTR_TAC >> gvs[]) >>
  strip_tac >> rpt (pairarg_tac >> gvs[]) >>
  qmatch_asmsub_abbrev_tac `apply_all st0` >>
  `MEM p st0.revoked` by simp[Abbr`st0`] >>
  drule_all apply_all_quiet >> strip_tac >>
  first_x_assum drule_all >>
  simp[quiet_def, Abbr`st0`, ALOOKUP_aset] >> rw[] >> gvs[]
QED

Theorem step_events_quiet:
  ∀evs st st' outs.
    MEM p st.revoked ∧ ¬MEM (Key 7) evs ∧ step_events st evs = (st',outs) ⇒
    quiet p st st' outs
Proof
  Induct >> simp[step_events_def]
  >- simp[quiet_def] >>
  rpt gen_tac >> strip_tac >> rpt (pairarg_tac >> gvs[]) >>
  Cases_on `handle_event st h` >>
  `MEM p q.revoked ∧ q.res = st.res` by metis_tac[handle_event_quiet] >>
  gvs[settle_def] >>
  drule_all drain_quiet >> strip_tac >>
  `MEM p s1.revoked` by gvs[quiet_def] >>
  first_x_assum drule_all >> strip_tac >>
  gvs[quiet_def]
QED

Theorem mouse_no_key:
  ¬MEM (Key k) (mouse p fin)
Proof
  simp[mouse_def] >> rpt (CASE_TAC >> simp[])
QED

Theorem tty_feed_no_grant:
  b ≠ 7 ∧ tty_feed p b = (p',evs) ⇒ ¬MEM (Key 7) evs
Proof
  rw[tty_feed_def] >> gvs[mouse_no_key]
QED

Theorem feed_bytes_quiet:
  ∀bs st st' outs.
    MEM p st.revoked ∧ ¬MEM 7 bs ∧ feed_bytes st bs = (st',outs) ⇒
    quiet p st st' outs
Proof
  Induct >> simp[feed_bytes_def]
  >- simp[quiet_def] >>
  rpt gen_tac >> strip_tac >> rpt (pairarg_tac >> gvs[]) >>
  drule_all tty_feed_no_grant >> strip_tac >>
  qmatch_asmsub_abbrev_tac `step_events st0` >>
  `MEM p st0.revoked` by simp[Abbr`st0`] >>
  drule_all step_events_quiet >> strip_tac >>
  `MEM p s1.revoked` by gvs[quiet_def] >>
  first_x_assum drule_all >> strip_tac >>
  gvs[quiet_def, Abbr`st0`]
QED

Theorem MEM_TAKE_DROP[local]:
  ¬MEM (x:num) l ⇒ ¬MEM x (TAKE n l)
Proof
  metis_tac[MEM_TAKE]
QED

Theorem dturn_body_quiet:
  MEM p st.revoked ∧ ¬MEM 7 (DROP 6 rcd) ∧ dturn_body st rcd = (st',outs) ⇒
  quiet p st st' outs
Proof
  simp[dturn_body_def] >> strip_tac >> gvs[AllCaseEqs()] >>
  TRY (simp[quiet_def] >> NO_TAC)
  >- (irule feed_bytes_quiet >> simp[] >> first_assum (irule_at Any) >>
      metis_tac[MEM_TAKE]) >>
  qmatch_asmsub_abbrev_tac `settle (apply_cmsg st sender cm)` >>
  Cases_on `apply_cmsg st sender cm` >>
  drule_all apply_cmsg_quiet >> strip_tac >> gvs[settle_def] >>
  drule_all drain_quiet >> simp[quiet_def]
QED

(* A revoked resident stays silent and deaf for a whole turn, and stays
   revoked, unless the console presses the grant key: nothing is emitted
   to it, its state is not stepped, and its view updates are refused.
   (interactionNet's revoked_response_no_reaction, for the whole display
   turn including deliveries that were already pending.) *)
Theorem revoked_stays_silent:
  MEM p st.revoked ∧ p ≠ 254 ∧ no_grant rcd ∧ dturn st rcd = (st',outs) ⇒
  MEM p st'.revoked ∧ ALOOKUP st'.res p = ALOOKUP st.res p ∧
  EVERY (λm. m ≠ [] ∧ HD m ≠ p) outs
Proof
  simp[dturn_def, no_grant_def] >> strip_tac >> pairarg_tac >> gvs[] >>
  drule_all dturn_body_quiet >> simp[quiet_def, screen_out_def] >> rw[]
QED

Theorem revoked_update_refused:
  MEM p st.revoked ⇒ apply_cmsg st p (Upd i e bi cur v) = (st, [])
Proof
  rw[apply_cmsg_def] >>
  `receive_s F p i e bi cur v st.scene = st.scene` by (
    simp[receive_s_def] >>
    irule (iffRL LIST_EQ_REWRITE) >> rw[EL_MAP] >>
    simp[fetch "-" "surface_component_equality", ireceive_def, iadmits_def]) >>
  simp[set_scene_def, redraw_same, fetch "-" "disp_component_equality"]
QED

(* ---------- the screen follows the frame ---------- *)

Theorem lupdate_twice[local]:
  ∀l n a b. LUPDATE a n (LUPDATE b n l) = LUPDATE a n l
Proof
  Induct >> rw[LUPDATE_def] >> Cases_on `n` >> rw[LUPDATE_def]
QED

Theorem lupdate_same[local]:
  ∀l n. n < LENGTH l ⇒ LUPDATE (EL n l) n l = l
Proof
  Induct >> rw[LUPDATE_def] >> Cases_on `n` >> gvs[LUPDATE_def]
QED

Theorem lupdate_mid[local]:
  ∀pre x y rest. LUPDATE x (LENGTH pre) (pre ++ y::rest) = pre ++ x::rest
Proof
  Induct >> fs[LUPDATE_def]
QED

Theorem lupdate_mid2[local]:
  ∀pre x y rest. LUPDATE x (LENGTH pre) (pre ++ [y] ++ rest) = pre ++ [x] ++ rest
Proof
  Induct >> fs[LUPDATE_def]
QED

Theorem el_mid[local]:
  ∀pre x rest. EL (LENGTH pre) (pre ++ [x] ++ rest) = x ∧
               EL (LENGTH pre) (pre ++ x::rest) = x
Proof
  Induct >> fs[]
QED

Theorem diff_row_put:
  ∀a b px fr pre.
    LENGTH a = LENGTH b ∧ y < LENGTH fr ∧ EL y fr = pre ++ a ∧ px = LENGTH pre ⇒
    FOLDL put fr (diff_row y px a b) = LUPDATE (pre ++ b) y fr
Proof
  Induct >> rpt gen_tac >> Cases_on `b` >> simp[diff_row_def]
  >- (strip_tac >> metis_tac[lupdate_same]) >>
  strip_tac >> IF_CASES_TAC >> gvs[]
  >- (first_x_assum (qspecl_then [`t`,`fr`,`pre ++ [h]`] mp_tac) >>
      simp[] >> REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]) >>
  simp[put_def, lupdate_mid, lupdate_mid2] >>
  first_x_assum (qspecl_then
    [`t`,`LUPDATE (pre ++ h'::a) y fr`,`pre ++ [h']`] mp_tac) >>
  simp[EL_LUPDATE, lupdate_twice, lupdate_mid2]
QED

Theorem diff_rows_put:
  ∀a b py top.
    LIST_REL (λr r'. LENGTH r = LENGTH r') a b ∧ py = LENGTH top ⇒
    FOLDL put (top ++ a) (diff_rows py a b) = top ++ b
Proof
  Induct >> rpt gen_tac >> Cases_on `b` >> simp[diff_rows_def] >>
  strip_tac >> simp[FOLDL_APPEND] >>
  qspecl_then [`h`,`h'`,`0`,`top ++ h::a`,`[]`] mp_tac
    (Q.GEN `y` diff_row_put |> Q.SPEC `LENGTH (top:pixel list list)`) >>
  simp[el_mid, lupdate_mid, lupdate_mid2] >> strip_tac >>
  first_x_assum (qspecl_then [`t`,`LENGTH top + 1`,`top ++ [h']`] mp_tac) >>
  simp[] >> REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> simp[]
QED

(* A terminal that shows the old frame and applies the cell writes of a
   turn shows the new frame. *)
Theorem screen_follows:
  wf w h old ∧ wf w h new ⇒ FOLDL put old (diff_rows 0 old new) = new
Proof
  rw[wf_def] >>
  qspecl_then [`old`,`new`,`0`,`[]`] mp_tac diff_rows_put >> simp[] >>
  disch_then irule >>
  gvs[LIST_REL_EL_EQN, EVERY_EL]
QED

(* So the terminal follows the display: the cell writes the display sends
   at boot turn a blank terminal into the first frame, and the cell writes
   of each turn turn the frame before it into the frame after it, which
   (dturn_inv) is the composition of the scene the turn reached. *)
Theorem dboot_screen:
  FOLDL put (blank 80 24) (diff_rows 0 (blank 80 24) dinit.frame) = dinit.frame
Proof
  irule screen_follows >> qexistsl_tac [`24`,`80`] >>
  simp[wf_blank, dinit_def, wf_compose]
QED

Theorem dturn_screen:
  inv st ∧ dturn st rcd = (st',outs) ⇒
  FOLDL put st.frame (diff_rows 0 st.frame st'.frame) = st'.frame ∧
  st'.frame = compose st'.wd st'.ht st'.scene
Proof
  simp[dturn_def] >> strip_tac >> pairarg_tac >> gvs[] >>
  drule_all dturn_body_inv >> strip_tac >>
  conj_tac >- (
    irule screen_follows >> qexistsl_tac [`st.ht`,`st.wd`] >>
    gvs[inv_def, same_screen_def, wf_compose]) >>
  gvs[inv_def]
QED

(* An input event is delivered to at most one resident: the display does
   not broadcast.  (What that resident then does, such as asking for a
   rewire, is its own turn, taken by drain.) *)
Theorem event_one_delivery:
  LENGTH (SND (handle_event st ev)) ≤ 1
Proof
  Cases_on `ev` >> simp[handle_event_def, route_def] >>
  rpt (CASE_TAC >> simp[])
QED

(* ... and handling the event itself steps no resident and creates or
   changes no wire (peer, epoch, cursor, value): every surface afterwards
   is a surface from before with the same wire.  Only a resident's reply,
   admitted by the wire, or a rewire can do that. *)
Definition same_wires_def:
  same_wires (sc : surface list) sc' ⇔
    ∀t'. MEM t' sc' ⇒ ∃t. MEM t sc ∧ t.sid = t'.sid ∧ t.wire = t'.wire
End

Theorem same_wires_refl[simp]:
  same_wires sc sc
Proof
  rw[same_wires_def] >> metis_tac[]
QED

Theorem same_wires_move_s:
  same_wires sc (move_s i x y sc)
Proof
  rw[same_wires_def, move_s_def, MEM_MAP] >> qexists_tac `s` >> rw[]
QED

Theorem same_wires_raise_s:
  same_wires sc (raise_s i stamp sc)
Proof
  rw[same_wires_def, raise_s_def] >> Cases_on `find_s i sc` >> gvs[] >>
  TRY (imp_res_tac find_s_MEM >> qexists_tac `x` >> simp[] >> NO_TAC) >>
  gvs[MEM_FILTER] >> metis_tac[]
QED

Theorem event_keeps_residents:
  handle_event st ev = (st',dl) ⇒
  st'.res = st.res ∧ same_wires st.scene st'.scene
Proof
  Cases_on `ev` >> rw[handle_event_def] >>
  gvs[AllCaseEqs(), set_scene_def, same_wires_move_s, same_wires_raise_s] >>
  TRY (PairCases_on `d`) >> gvs[same_wires_move_s, same_wires_raise_s]
QED
