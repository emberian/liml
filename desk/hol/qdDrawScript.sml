(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  Pictures as residents write them: a list of opcodes, as a QuickDraw
  picture was.  An opcode is (name, numbers, strings).  `draw` turns a list
  of opcodes into a picture of qdPict (regions, paints, modes); it is total,
  and an opcode it does not know draws nothing.

  The pen state: paint, mode, face, origin, clip, and a stack of regions.

    ink [rgb]                 paint := solid colour
    pat [fg; bg; b0 .. b7]    paint := 8x8 pattern, one byte a row, msb left
    mode [k; a]               0 Copy 1 Or 2 Xor 3 Bic 4 Blend a
    face [k]                  0 plain 1 bold 2 large 3 large bold
    origin [dx; dy]
    rect oval [l;t;r;b]       fill;   rrect [l;t;r;b;k]
    frect foval [l;t;r;b;p]   frame with pen p;   frrect [l;t;r;b;k;p]
    line [x0;y0;x1;y1;pw;ph]  poly [x0;y0; x1;y1; ...]
    text [x;y] [s]            y is the top of the capitals
    bits [x;y;w] [rows]       a bitmap, rows of `#` and `.` separated by `/`
    bits2 [x;y;w] [rows]      the same, every pixel 2 by 2
    R O RR P                  push a rectangle, oval, rounded rectangle, polygon
    un in di                  union, intersection, difference of the top two
    sh [dx;dy]                move the top region
    fill                      pop and fill
    clip / unclip             pop into the clip / remove the clip

  A surface table is what the compositor resident keeps: one entry per
  surface, top first among siblings: (id, parent, x, y, hidden, shape
  opcodes, picture opcodes).  tree_of builds the first-child / next-sibling
  tree of qdSurf from it.
*)
Theory qdDraw
Ancestors
  arithmetic list rich_list pair option integer mlstring resBase
  qdRow qdRegion qdPict qdSurf qdText qdFont

Definition ia_def:
  (ia [] (k:num) = (0:int)) ∧
  (ia (x::xs) k = if k = 0 then x else ia xs (nsub k 1))
End

Definition sa_def:
  (sa [] (k:num) = «») ∧
  (sa (x::xs) k = if k = 0 then x else sa xs (nsub k 1))
End

Definition codes_def:
  (codes [] = []) ∧
  (codes (c::cs) = ORD c :: codes cs)
End

Definition pairs_def:
  (pairs [] = []) ∧
  (pairs [x] = []) ∧
  (pairs (x::y::r) = ((x:int), (y:int)) :: pairs r)
End

(* the 8 bits of a byte, most significant first *)
Definition bits8_def:
  (bits8 (n:num) 0 acc = acc) ∧
  (bits8 n (SUC k) acc = bits8 (n DIV 2) k ((n MOD 2 = 1) :: acc))
End

Definition pat_rows_def:
  (pat_rows [] = []) ∧
  (pat_rows (b::bs) = bits8 (i2n b) 8 [] :: pat_rows bs)
End

Definition mode_of_def:
  mode_of (k:int) (a:int) =
    if k = 1 then Or else if k = 2 then Xor else if k = 3 then Bic
    else if k = 4 then Blend (i2n a) else Copy
End

(* text in a face at (x,y) *)
Definition str_rgn_def:
  str_rgn (fc:num) (x:int) (y:int) s =
    if fc < 2 then text_rgn (face fc) x y (codes (explode s))
    else Shift x y (Dbl (text_rgn (face (nsub fc 2)) 0 0 (codes (explode s))))
End

Definition str_width_def:
  str_width (fc:num) s =
    if fc < 2 then text_width (face fc) (codes (explode s))
    else 2 * text_width (face (nsub fc 2)) (codes (explode s))
End

Definition placed_def:
  placed (ox:int) (oy:int) clipped cl rg =
    if clipped then Inter cl (Shift ox oy rg) else Shift ox oy rg
End

(* acc is the picture so far, newest first *)
Definition draw_def:
  (draw pt m (fc:num) (ox:int) (oy:int) clipped cl stk [] acc = REVERSE acc) ∧
  (draw pt m fc ox oy clipped cl stk ((nm, a, s)::ops) acc =
     if nm = «ink» then draw (Solid (i2n (ia a 0))) m fc ox oy clipped cl stk ops acc
     else if nm = «pat» then
       draw (Pat (pat_rows (DROP 2 a)) (i2n (ia a 0)) (i2n (ia a 1)) 0 0)
            m fc ox oy clipped cl stk ops acc
     else if nm = «mode» then draw pt (mode_of (ia a 0) (ia a 1)) fc ox oy clipped cl stk ops acc
     else if nm = «face» then draw pt m (i2n (ia a 0)) ox oy clipped cl stk ops acc
     else if nm = «origin» then draw pt m fc (ia a 0) (ia a 1) clipped cl stk ops acc
     else if nm = «rect» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (Rect (ia a 0) (ia a 1) (ia a 2) (ia a 3)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «oval» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (Oval (ia a 0) (ia a 1) (ia a 2) (ia a 3)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «rrect» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (RRect (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «frect» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (frame_rect (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «foval» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (frame_oval (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «frrect» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl
             (frame_rrect (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4) (ia a 5)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «line» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl
             (line_poly (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4) (ia a 5)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «poly» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (Poly (pairs a)), paint_shift ox oy pt, m) :: acc)
     else if nm = «text» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl (str_rgn fc (ia a 0) (ia a 1) (sa s 0)),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «bits» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl
             (Text (ia a 0) (ia a 1) [(i2n (ia a 2), art_rows (explode (sa s 0)) [] [])]),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «bits2» then
       draw pt m fc ox oy clipped cl stk ops
         ((placed ox oy clipped cl
             (Shift (ia a 0) (ia a 1)
                (Dbl (Text 0 0 [(i2n (ia a 2), art_rows (explode (sa s 0)) [] [])]))),
           paint_shift ox oy pt, m) :: acc)
     else if nm = «R» then
       draw pt m fc ox oy clipped cl (Rect (ia a 0) (ia a 1) (ia a 2) (ia a 3) :: stk) ops acc
     else if nm = «O» then
       draw pt m fc ox oy clipped cl (Oval (ia a 0) (ia a 1) (ia a 2) (ia a 3) :: stk) ops acc
     else if nm = «RR» then
       draw pt m fc ox oy clipped cl
            (RRect (ia a 0) (ia a 1) (ia a 2) (ia a 3) (ia a 4) :: stk) ops acc
     else if nm = «P» then draw pt m fc ox oy clipped cl (Poly (pairs a) :: stk) ops acc
     else if nm = «sh» then
       (case stk of
          [] => draw pt m fc ox oy clipped cl stk ops acc
        | (r1::rest) => draw pt m fc ox oy clipped cl (Shift (ia a 0) (ia a 1) r1 :: rest) ops acc)
     else if nm = «fill» then
       (case stk of
          [] => draw pt m fc ox oy clipped cl stk ops acc
        | (r1::rest) =>
            draw pt m fc ox oy clipped cl rest ops
              ((placed ox oy clipped cl r1, paint_shift ox oy pt, m) :: acc))
     else if nm = «clip» then
       (case stk of
          [] => draw pt m fc ox oy clipped cl stk ops acc
        | (r1::rest) => draw pt m fc ox oy T (Shift ox oy r1) rest ops acc)
     else if nm = «unclip» then draw pt m fc ox oy F Empty stk ops acc
     else
       (case stk of
          (r2::r1::rest) =>
            if nm = «un» then draw pt m fc ox oy clipped cl (Union r1 r2 :: rest) ops acc
            else if nm = «in» then draw pt m fc ox oy clipped cl (Inter r1 r2 :: rest) ops acc
            else if nm = «di» then draw pt m fc ox oy clipped cl (Diff r1 r2 :: rest) ops acc
            else draw pt m fc ox oy clipped cl stk ops acc
        | _ => draw pt m fc ox oy clipped cl stk ops acc))
End

(* the picture a list of opcodes draws *)
Definition pic_of_def:
  pic_of ops = draw (Solid 0) Copy 0 0 0 F Empty [] ops []
End

(* the union of what a list of opcodes paints: a surface's shape *)
Definition rgn_of_pic_def:
  (rgn_of_pic [] = Empty) ∧
  (rgn_of_pic ((rg, pt, m)::pic) = if NULL pic then rg else Union rg (rgn_of_pic pic))
End

Definition shape_of_def:
  shape_of ops = rgn_of_pic (pic_of ops)
End

(* ---------- the surface table ---------- *)

(* entries: (id, parent, x, y, hidden, shape opcodes, picture opcodes), top
   first among siblings; the children of `pid` as a sibling chain.  `fuel`
   bounds the depth; `rest` is the part of the table still to scan for this
   chain and `all` the whole table. *)
Definition tree_go_def:
  (tree_go (0:num) all rest (pid:num) = Leaf) ∧
  (tree_go (SUC k) all [] pid = Leaf) ∧
  (tree_go (SUC k) all (((i:num), (p:num), (x:int), (y:int), (hid:bool), shp, pic)::rest) pid =
     if p = pid ∧ ¬hid then
       Node i x y (shape_of shp) (pic_of pic) (tree_go k all all i)
            (tree_go (SUC k) all rest pid)
     else tree_go (SUC k) all rest pid)
End

Definition tree_of_def:
  tree_of tbl = tree_go 64 tbl tbl 0
End

(* ---------- to the device ---------- *)

(* machine's video op 1 SPANS (design/MACHINE.md): per span
     y u16, x0 u16, x1 u16, mode u8, alpha u8, paint u8, then
     0: rgb | 1: bits[8] ax ay fg bg | 2: 3 bytes a pixel
   little endian.  Bytes are accumulated newest first. *)
Definition put16_def:
  put16 (i:int) acc = CHR ((i2n i DIV 256) MOD 256) :: CHR (i2n i MOD 256) :: acc
End

Definition put_rgb_def:
  put_rgb (c:num) acc =
    CHR (c MOD 256) :: CHR ((c DIV 256) MOD 256) :: CHR ((c DIV 65536) MOD 256) :: acc
End

Definition row_byte_def:
  (row_byte rows (y:int) (x:int) 0 (n:num) = n) ∧
  (row_byte rows y x (SUC k) n =
     row_byte rows y (x + 1) k (2 * n + (if bit_at rows x y then 1 else 0)))
End

Definition pat_put_def:
  (pat_put rows (y:int) 0 acc = acc) ∧
  (pat_put rows y (SUC k) acc = pat_put rows (y + 1) k (CHR (row_byte rows y 0 8 0) :: acc))
End

Definition img_put_def:
  (img_put pt (y:int) (x:int) 0 acc = acc) ∧
  (img_put pt y x (SUC k) acc = img_put pt y (x + 1) k (put_rgb (paint_at pt x y) acc))
End

Definition mode_put_def:
  mode_put m acc =
    case m of
      Copy => CHR 0 :: CHR 0 :: acc
    | Or => CHR 0 :: CHR 1 :: acc
    | Xor => CHR 0 :: CHR 2 :: acc
    | Bic => CHR 0 :: CHR 3 :: acc
    | Blend a => CHR (a MOD 256) :: CHR 4 :: acc
End

Definition span_put_def:
  span_put ((y:int), (x0:int), (x1:int), pt, m) acc =
    case pt of
      Solid c => put_rgb c (CHR 0 :: mode_put m (put16 x1 (put16 x0 (put16 y acc))))
    | Pat rows fg bg ax ay =>
        put_rgb bg (put_rgb fg
          (CHR (i2n (imod ay 8)) :: CHR (i2n (imod ax 8)) ::
           pat_put rows 0 8 (CHR 1 :: mode_put m (put16 x1 (put16 x0 (put16 y acc))))))
    | Img ax ay rows =>
        img_put pt y x0 (ilen x0 x1)
          (CHR 2 :: mode_put m (put16 x1 (put16 x0 (put16 y acc))))
End

Definition spans_put_def:
  (spans_put [] acc = acc) ∧
  (spans_put (s::ss) acc = spans_put ss (span_put s acc))
End

(* op 1 (SPANS) of the video port: what a `ref Port` for port 1 is told (the bytes after the port) *)
Definition video_bytes_def:
  video_bytes spans = implode (REVERSE (spans_put spans [CHR 1]))
End

(* ---------- what the compositor resident calls ---------- *)

(* the frame for a new surface table, given the last one: the device bytes *)
Definition desk_frame_def:
  desk_frame (w:int) (h:int) (bg:num) old new =
    video_bytes (SND (cstep w h bg (screen_layers w h (tree_of old)) (tree_of new)))
End

Definition desk_full_def:
  desk_full (w:int) (h:int) (bg:num) new = video_bytes (compose w h bg (tree_of new))
End

Definition desk_hit_def:
  desk_hit tbl (x:int) (y:int) = hit (tree_of tbl) x y
End
