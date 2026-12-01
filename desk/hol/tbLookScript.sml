(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  The look of the toolbox: what a window frame, a button, a scroll bar, a
  menu and an icon are, as pictures.  Each is a function from a few numbers
  and strings to opcodes of qdDraw.  This is the Appearance Manager of the
  machine: in the image, compiled, pure.  The window manager and the control
  library (residents, desk/res) decide when to draw these and what a press
  on one means; nothing here keeps state or receives an event.

  The geometry a resident needs to interpret a press is here too, next to
  the drawing it must agree with: win_part, menu_bar_hit, menu_hit.
*)
Theory tbLook
Ancestors
  arithmetic list rich_list pair option integer mlstring resBase
  qdRow qdRegion qdPict qdSurf qdText qdFont qdDraw

(* ---------- colours ---------- *)

Definition c_white_def:
  c_white = (16777215:int)
End
Definition c_face_def:   (* DDDDDD *)
  c_face  = (14540253:int)
End
Definition c_lite_def:   (* EEEEEE *)
  c_lite  = (15658734:int)
End
Definition c_mid_def:   (* BBBBBB *)
  c_mid   = (12303291:int)
End
Definition c_dark_def:   (* 888888 *)
  c_dark  = (8947848:int)
End
Definition c_dim_def:   (* 555555 *)
  c_dim   = (5592405:int)
End
Definition c_sel_def:   (* 333399: selection *)
  c_sel   = (3355545:int)
End
Definition c_ember_def:   (* E8643C: the machine's colour *)
  c_ember = (15230012:int)
End
Definition c_desk_def:   (* 3A8FA0 *)
  c_desk  = (3837856:int)
End
Definition c_desk2_def:   (* 348698 *)
  c_desk2 = (3442328:int)
End

(* ---------- opcode builders ---------- *)

Definition ink_def:
  ink (c:int) = («ink», [c], ([] : mlstring list))
End
Definition rc_def:
  rc (l:int) (t:int) (r:int) (b:int) = («rect», [l; t; r; b], ([] : mlstring list))
End
Definition frc_def:
  frc (l:int) (t:int) (r:int) (b:int) = («frect», [l; t; r; b; 1], ([] : mlstring list))
End
Definition rrc_def:
  rrc (l:int) (t:int) (r:int) (b:int) (k:int) = («rrect», [l; t; r; b; k], ([] : mlstring list))
End
Definition frrc_def:
  frrc (l:int) (t:int) (r:int) (b:int) (k:int) (p:int) = («frrect», [l; t; r; b; k; p], ([] : mlstring list))
End
Definition txt_def:
  txt (x:int) (y:int) s = («text», [x; y], [s])
End
Definition fce_def:
  fce (k:int) = («face», [k], ([] : mlstring list))
End
Definition btm_def:
  btm (x:int) (y:int) (w:int) s = («bits», [x; y; w], [s])
End

Definition sw_def:
  sw (fc:num) s = n2i (str_width fc s)
End

(* a raised (or pressed) panel with a one pixel outline *)
Definition bevel_def:
  bevel (l:int) (t:int) (r:int) (b:int) (down:bool) =
    [ink 0; frc l t r b;
     ink (if down then c_dark else c_face); rc (l + 1) (t + 1) (isub r 1) (isub b 1);
     ink (if down then c_dim else c_white);
     rc (l + 1) (t + 1) (isub r 2) (t + 2); rc (l + 1) (t + 1) (l + 2) (isub b 2);
     ink (if down then c_mid else c_dark);
     rc (l + 2) (isub b 2) (isub r 1) (isub b 1); rc (isub r 2) (t + 2) (isub r 1) (isub b 1)]
End

(* ---------- buttons, check boxes, radio buttons ---------- *)

(* state: 0 normal, 1 pressed, 2 disabled; dflt: the default ring *)
Definition look_button_def:
  look_button (l:int) (t:int) (r:int) (b:int) (st:int) (dflt:bool) s =
    (if dflt then [ink 0; frrc (isub l 4) (isub t 4) (r + 4) (b + 4) 8 2] else []) ++
    [ink 0; frrc l t r b 5 1;
     ink (if st = 1 then c_dark else c_face); rrc (l + 1) (t + 1) (isub r 1) (isub b 1) 4;
     ink (if st = 1 then c_dim else c_white); rc (l + 4) (t + 1) (isub r 4) (t + 2);
     rc (l + 1) (t + 4) (l + 2) (isub b 4);
     ink (if st = 1 then c_mid else c_dark); rc (l + 4) (isub b 2) (isub r 4) (isub b 1);
     rc (isub r 2) (t + 4) (isub r 1) (isub b 4);
     ink (if st = 2 then c_dark else if st = 1 then c_white else 0); fce 1;
     txt (idiv (isub (l + r) (sw 1 s)) 2) (idiv (isub (t + b) 9) 2) s; fce 0; ink 0]
End

Definition look_check_def:
  look_check (x:int) (y:int) (on:bool) (st:int) s =
    bevel x y (x + 12) (y + 12) (st = 1) ++
    (if on then [ink 0; («line», [x + 3; y + 3; x + 9; y + 9; 2; 1], []);
                 («line», [x + 9; y + 3; x + 3; y + 9; 2; 1], [])] else []) ++
    [ink (if st = 2 then c_dark else 0); txt (x + 18) (y + 2) s; ink 0]
End

Definition look_radio_def:
  look_radio (x:int) (y:int) (on:bool) (st:int) s =
    [ink 0; («oval», [x; y; x + 12; y + 12], []);
     ink (if st = 1 then c_dark else c_face); («oval», [x + 1; y + 1; x + 11; y + 11], [])] ++
    (if on then [ink 0; («oval», [x + 3; y + 3; x + 9; y + 9], [])] else []) ++
    [ink (if st = 2 then c_dark else 0); txt (x + 18) (y + 2) s; ink 0]
End

(* ---------- scroll bars ---------- *)

(* a vertical scroll bar 16 wide at (x,y), h tall; the thumb is tl long at
   offset tp inside the track of h - 32; part pressed: 0 none 1 up 2 down 3 thumb *)
Definition look_vscroll_def:
  look_vscroll (x:int) (y:int) (h:int) (tp:int) (tl:int) (on:bool) (pp:int) =
    [ink 0; frc x y (x + 16) (y + h);
     («pat», [if on then c_mid else c_lite; c_lite; 170; 85; 170; 85; 170; 85; 170; 85], []);
     rc (x + 1) (y + 16) (x + 15) (isub (y + h) 16)] ++
    bevel x y (x + 16) (y + 16) (pp = 1) ++
    [ink (if on then 0 else c_dark);
     («poly», [x + 8; y + 4; x + 12; y + 10; x + 4; y + 10], [])] ++
    bevel x (isub (y + h) 16) (x + 16) (y + h) (pp = 2) ++
    [ink (if on then 0 else c_dark);
     («poly», [x + 4; isub (y + h) 11; x + 12; isub (y + h) 11; x + 8; isub (y + h) 5], [])] ++
    (if on then
       bevel x (y + 15 + tp) (x + 16) (y + 17 + tp + tl) (pp = 3) ++
       [ink c_dark;
        rc (x + 5) (y + 13 + tp + idiv tl 2) (x + 11) (y + 14 + tp + idiv tl 2);
        rc (x + 5) (y + 16 + tp + idiv tl 2) (x + 11) (y + 17 + tp + idiv tl 2);
        rc (x + 5) (y + 19 + tp + idiv tl 2) (x + 11) (y + 20 + tp + idiv tl 2)]
     else []) ++ [ink 0]
End

(* ---------- text fields and lists ---------- *)

Definition look_field_def:
  look_field (l:int) (t:int) (r:int) (b:int) (focus:bool) =
    [ink c_dark; frc l t r b; ink 0; frc (l + 1) (t + 1) (isub r 1) (isub b 1);
     ink c_white; rc (l + 2) (t + 2) (isub r 2) (isub b 2)] ++
    (if focus then [ink c_sel; («frrect», [isub l 2; isub t 2; r + 2; b + 2; 4; 2], [])] else []) ++
    [ink 0]
End

(* ---------- windows ---------- *)

(* The frame of a document window w by h, title bar 20 high, a status bar 16
   high at the bottom holding the grow box.  The content is a separate
   surface at (1,20) of size (w - 2) by (h - 37).
   kind 0 document, 1 dialog (no boxes, no grow), 2 collapsed (title only). *)
Definition look_box_def:
  look_box (x:int) (y:int) (down:bool) =
    [ink c_face; rc (isub x 2) (isub y 1) (x + 13) (y + 12)] ++ bevel x y (x + 11) (y + 11) down
End

Definition look_win_def:
  look_win (w:int) (h:int) (active:bool) (kind:int) (pp:int) title status =
    [ink c_dim; rc 2 2 (w + 2) (h + 2);                       (* the shadow *)
     ink 0; rc 0 0 w h;
     ink c_face; rc 1 1 (isub w 1) 19] ++
    (if active then
       [ink c_white; rc 1 1 (isub w 1) 2; rc 1 1 2 19; ink c_mid; rc 2 18 (isub w 1) 19;
        («pat», [c_dark; c_face; 255; 0; 255; 0; 255; 0; 255; 0], []);
        rc 5 4 (isub w 5) 16] ++
       (if kind = 1 then [] else
          look_box 8 4 (pp = 2) ++ look_box (isub w 19) 4 (pp = 4) ++
          look_box (isub w 34) 4 (pp = 3) ++
          [ink 0; frc (isub w 32) 6 (isub w 27) 11;            (* zoom: a small box in the box *)
           rc (isub w 17) 8 (isub w 10) 10])                   (* collapse: a bar *)
     else []) ++
    [ink c_face;
     rc (isub (idiv (isub w (sw 1 title)) 2) 7) 3 (idiv (w + sw 1 title) 2 + 7) 17;
     ink (if active then 0 else c_dark); fce 1;
     txt (idiv (isub w (sw 1 title)) 2) 5 title; fce 0] ++
    (if kind = 2 then [] else
       [ink c_white; rc 1 20 (isub w 1) (isub h 17);
        ink 0; rc 0 (isub h 17) w (isub h 16);
        ink c_face; rc 1 (isub h 16) (isub w 1) (isub h 1);
        ink c_white; rc 1 (isub h 16) (isub w 1) (isub h 15);
        ink c_dim; txt 6 (isub h 13) status] ++
       (if kind = 0 ∧ active then
          [ink c_dark;
           («line», [isub w 4; isub h 13; isub w 13; isub h 4; 1; 1], []);
           («line», [isub w 4; isub h 9; isub w 9; isub h 4; 1; 1], []);
           («line», [isub w 4; isub h 5; isub w 5; isub h 4; 1; 1], [])]
        else [])) ++
    [ink 0]
End

(* the shape of that frame: the box and its shadow *)
Definition win_shape_def:
  win_shape (w:int) (h:int) (kind:int) =
    if kind = 2 then [(«R», [0; 0; w; 20], ([] : mlstring list)); («R», [2; 2; w + 2; 22], []); («un», [], []); («fill», [], [])]
    else [(«R», [0; 0; w; h], []); («R», [2; 2; w + 2; h + 2], []); («un», [], []); («fill», [], [])]
End

(* which part of a window frame is at (x,y), in the frame's coordinates:
   0 nothing, 1 the title bar (drag), 2 close, 3 zoom, 4 collapse, 5 grow,
   6 the content, 7 the status bar *)
Definition win_part_def:
  win_part (w:int) (h:int) (kind:int) (x:int) (y:int) =
    if x < 0 ∨ w ≤ x ∨ y < 0 ∨ (if kind = 2 then 20 else h) ≤ y then (0:int)
    else if y < 20 then
      (if kind = 1 then 1
       else if 8 ≤ x ∧ x < 19 ∧ 4 ≤ y ∧ y < 15 then 2
       else if isub w 34 ≤ x ∧ x < isub w 23 ∧ 4 ≤ y ∧ y < 15 then 3
       else if isub w 19 ≤ x ∧ x < isub w 8 ∧ 4 ≤ y ∧ y < 15 then 4
       else 1)
    else if isub h 17 ≤ y then
      (if kind = 0 ∧ isub w 16 ≤ x then 5 else 7)
    else 6
End

(* ---------- menus ---------- *)

(* the menu bar: titles in bold, 20 high; `hi` is the open title or -1.
   The first title is the machine's mark (glyph 6). *)
Definition bar_items_def:
  (bar_items [] (x:int) (k:int) (hi:int) = []) ∧
  (bar_items (s::ss) x k hi =
     (if k = hi then [ink c_sel; rc (isub x 9) 1 (x + sw 1 s + 9) 20; ink c_white]
      else [ink (if k = 0 then c_ember else 0)]) ++
     [txt x 5 s] ++ bar_items ss (x + sw 1 s + 18) (k + 1) hi)
End

Definition look_menubar_def:
  look_menubar (w:int) titles (hi:int) clock =
    [ink c_white; rc 0 0 w 20; ink 0; rc 0 20 w 21;
     rc 0 0 5 1; rc 0 1 3 2; rc 0 2 2 3; rc 0 3 1 5;            (* the rounded corners *)
     rc (isub w 5) 0 w 1; rc (isub w 3) 1 w 2; rc (isub w 2) 2 w 3; rc (isub w 1) 3 w 5;
     fce 1] ++
    bar_items titles 18 0 hi ++
    [ink 0; fce 0; txt (isub (isub w 14) (sw 0 clock)) 5 clock]
End

(* which title is at x (or -1), and where title k starts *)
Definition bar_hit_def:
  (bar_hit [] (x0:int) (k:int) (x:int) = (isub 0 1)) ∧
  (bar_hit (s::ss) x0 k x =
     if isub x0 9 ≤ x ∧ x < x0 + sw 1 s + 9 then k
     else bar_hit ss (x0 + sw 1 s + 18) (k + 1) x)
End

Definition bar_x_def:
  (bar_x [] (x0:int) (k:int) = x0) ∧
  (bar_x (s::ss) x0 k = if k = 0 then isub x0 9 else bar_x ss (x0 + sw 1 s + 18) (isub k 1))
End

(* a pull-down menu.  An item is (label, key, flags): key is a character
   code or 0; flags: 1 disabled, 2 checked, 4 has a submenu; an empty label
   is a separator.  Items are 18 high, separators 8. *)
Definition item_h_def:
  item_h (s, (k:int), (fl:int)) = if s = «» then (8:int) else 18
End

Definition menu_h_def:
  (menu_h [] = (4:int)) ∧
  (menu_h (it::its) = item_h it + menu_h its)
End

Definition menu_w_def:
  (menu_w [] = (60:int)) ∧
  (menu_w ((s, (k:int), (fl:int))::its) = imax (sw 0 s + 70) (menu_w its))
End

Definition menu_items_def:
  (menu_items [] (w:int) (y:int) (k:int) (hi:int) = []) ∧
  (menu_items ((s, (key:int), (fl:int))::its) w y k hi =
     (if s = «» then
        [(«pat», [c_dark; c_white; 170; 170; 170; 170; 170; 170; 170; 170], []);
         rc 1 (y + 3) (isub w 1) (y + 4)]
      else
        (if k = hi ∧ imod fl 2 = 0 then [ink c_sel; rc 1 y (isub w 1) (y + 18); ink c_white]
         else [ink (if imod fl 2 = 1 then c_mid else 0)]) ++
        [txt 18 (y + 4) s] ++
        (if imod (idiv fl 2) 2 = 1 then [(«text», [5; y + 4], [implode [CHR 2]])] else []) ++
        (if imod (idiv fl 4) 2 = 1 then [(«text», [isub w 12; y + 4], [implode [CHR 3]])] else []) ++
        (if 0 < key then
           [(«text», [isub w 34; y + 4], [implode [CHR 1]]);
            («text», [isub w 22; y + 4], [implode [CHR (i2n key)]])]
         else [])) ++
     menu_items its w (y + item_h (s, key, fl)) (k + 1) hi)
End

Definition look_menu_def:
  look_menu items (hi:int) =
    [ink c_dim; rc 3 3 (menu_w items + 3) (menu_h items + 3);
     ink 0; rc 0 0 (menu_w items) (menu_h items);
     ink c_white; rc 1 0 (isub (menu_w items) 1) (isub (menu_h items) 1)] ++
    menu_items items (menu_w items) 2 0 hi ++ [ink 0]
End

Definition menu_shape_def:
  menu_shape items =
    [(«R», [0; 0; menu_w items; menu_h items], ([] : mlstring list));
     («R», [3; 3; menu_w items + 3; menu_h items + 3], []); («un», [], []); («fill», [], [])]
End

(* which item is at y (or -1); separators and disabled items are -1 *)
Definition menu_hit_def:
  (menu_hit [] (y0:int) (k:int) (y:int) = (isub 0 1)) ∧
  (menu_hit ((s, (key:int), (fl:int))::its) y0 k y =
     if y0 ≤ y ∧ y < y0 + item_h (s, key, fl) then
       (if s = «» ∨ imod fl 2 = 1 then isub 0 1 else k)
     else menu_hit its (y0 + item_h (s, key, fl)) (k + 1) y)
End

(* ---------- icons ---------- *)

(* 16 by 16 art drawn double.  One bitmap per colour: outline, fill, shade. *)
Definition icon_art_def:
  icon_art (k:int) =
    if k = 1 then        (* a folder *)
      («................/.#####........../#.....#........./#......#######./#.............#/#.............#/#.............#/#.............#/#.............#/#.............#/#.............#/#.............#/#.............#/###############/................/................»,
       «................/................/.#####........../.######......../.#############./.#############./.#############./.#############./.#############./.#############./.#############./.#############./.#############./................/................/................»,
       «................/................/................/................/................/............##./............##./............##./............##./............##./............##./..############./.#############./................/................/................»,
       (10066431:int), (7829503:int))
    else if k = 2 then   (* a document *)
      («..#########...../..#.......##..../..#.......#.#.../..#.......####../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..#..........#../..############../................»,
       «................/...#######....../...#######.#..../...#######....../...##########.../...##########.../...##########.../...##########.../...##########.../...##########.../...##########.../...##########.../...##########.../...##########.../................/................»,
       «................/................/................/................/................/....########..../................/....########..../................/....######....../................/....########..../................/................/................/................»,
       (16777215:int), (10066329:int))
    else if k = 3 then   (* the trash *)
      («................/......####....../...##########.../...#........#.../...##########.../....#......#..../....#.#.#..#..../....#.#.#..#..../....#.#.#..#..../....#.#.#..#..../....#.#.#..#..../....#.#.#..#..../....#......#..../....########..../................/................»,
       «................/................/................/....########..../................/.....######...../.....######...../.....######...../.....######...../.....######...../.....######...../.....######...../.....######...../................/................/................»,
       «................/................/................/................/................/..........#...../..........#...../..........#...../..........#...../..........#...../..........#...../..........#...../................/................/................/................»,
       (14540253:int), (10066329:int))
    else if k = 4 then   (* the machine: a disk of the store *)
      («................/..############../.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.##############./.#............#./.#............#./.#............#./..############../................/................»,
       «................/................/..############../..############../..############../..############../..############../..############../..############../................/..############../..############../..############../................/................/................»,
       «................/................/................/................/................/................/................/................/................/................/................/..........##..../................/................/................/................»,
       (14540253:int), (15230012:int))
    else                 (* an application: a note pad *)
      («................/.##############./.#............#./.##############./.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.#............#./.##############./................/................»,
       «................/................/..############../................/..############../..############../..############../..############../..############../..############../..############../..############../..############../................/................/................»,
       «................/................/................/................/................/...#########.../................/...#######...../................/...#########.../................/...#####......./................/................/................/................»,
       (16774604:int), (15230012:int))
End

Definition icon_layer_def:
  icon_layer (x:int) (y:int) art (c:int) = [ink c; («bits2», [x; y; 16], [art])]
End

(* an icon at (x,y), 32 by 32, with its name centred beneath *)
Definition look_icon_def:
  look_icon (x:int) (y:int) (k:int) (sel:bool) s =
    case icon_art k of
      (line, fill, shade, cfill, cshade) =>
        icon_layer x y fill (if sel then c_dark else cfill) ++
        icon_layer x y shade (if sel then c_dim else cshade) ++
        icon_layer x y line 0 ++
        (if sel then
           [ink 0; rc (isub (x + 16) (idiv (sw 0 s) 2 + 3)) (y + 35)
                      (x + 16 + idiv (sw 0 s) 2 + 4) (y + 49); ink c_white]
         else
           [ink c_white; rc (isub (x + 16) (idiv (sw 0 s) 2 + 3)) (y + 35)
                           (x + 16 + idiv (sw 0 s) 2 + 4) (y + 49); ink 0]) ++
        [txt (isub (x + 16) (idiv (sw 0 s) 2)) (y + 37) s; ink 0]
End

(* the desktop's own picture *)
Definition look_desk_def:
  look_desk (w:int) (h:int) =
    [(«pat», [c_desk; c_desk2; 136; 0; 34; 0; 136; 0; 34; 0], ([] : mlstring list)); rc 0 0 w h; ink 0]
End
