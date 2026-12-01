(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  The look of the living machine: the things classic toolboxes had no
  pictures for, because they did not exist there.

    look_surface   a surface with its frame: a corner to turn it over, its
                   wires and waiting strands counted, and along the bottom
                   its journal as a strip you scrub
    look_open      the same surface turned over, in place: the resident's
                   state, verbs, code, wires, strands, and the theorems
                   about it with whether each has been built
    look_moment    a captured moment, an object you hold
    look_gate      the gate: outputs held for the world, visibly waiting
    look_wire      a reference, as a line between two things; cut, a stub
    look_strand    a request waiting for its reply
    look_branch    the edge of one living desktop among several
    look_seat      another participant's pointer, named
    look_trunk     the top of the screen: the machine's own history strip
                   and who is present

  Pure functions to opcodes of qdDraw, as tbLook's are.
*)
Theory lvLook
Ancestors
  arithmetic list rich_list pair option integer mlstring resBase
  qdRow qdRegion qdPict qdSurf qdText qdFont qdDraw tbLook

Definition c_ink_def:
  c_ink = (2236962:int)          (* 222222 *)
End
Definition c_paper_def:
  c_paper = (16447462:int)       (* FAF7E6: the back of a surface *)
End
Definition c_live_def:
  c_live = (3055480:int)         (* 2E9F78: live, proved *)
End
Definition c_wait_def:
  c_wait = (14653466:int)        (* DF981A: waiting, unbuilt *)
End
Definition c_cut_def:
  c_cut = (12597547:int)         (* C0392B: cut, revoked *)
End
Definition c_past_def:
  c_past = (6190208:int)         (* 5E7480 *)
End

(* ticks of a journal strip from x, one every 6 pixels; record `at` is the knob *)
Definition ticks_def:
  (ticks (0:num) (x:int) (y:int) (k:int) (at:int) = []) ∧
  (ticks (SUC n) x y k at =
     (if k = at then [ink c_ember; rc (isub x 1) (isub y 3) (x + 3) (y + 8); ink c_past]
      else if at < k then [ink c_mid; rc x y (x + 1) (y + 5); ink c_past]
      else [rc x y (x + 1) (y + 5)]) ++
     ticks n (x + 6) y (k + 1) at)
End

(* a journal strip: n records, the knob at record `at` (the present when at = n - 1) *)
Definition look_strip_def:
  look_strip (x:int) (y:int) (w:int) (n:int) (at:int) =
    [ink c_lite; rc x y (x + w) (y + 11); ink c_mid; rc x y (x + w) (y + 1); ink c_past] ++
    ticks (i2n (imin n (idiv (isub w 12) 6))) (x + 6) (y + 3) 0 at ++ [ink 0]
End

(* a small count with a mark: wires (a dot on a line) or strands (a ring) *)
Definition look_count_def:
  look_count (x:int) (y:int) (kind:int) (n:int) =
    (if kind = 0 then [ink c_live; rc x (y + 4) (x + 8) (y + 5); («oval», [x + 5; y + 1; x + 12; y + 8], [])]
     else [ink c_wait; («foval», [x + 2; y; x + 11; y + 9; 2], [])]) ++
    [ink c_ink; txt (x + 15) y (int_to_str n); ink 0]
End

(* A surface: content w by (h - 33) at (1,20).  The title bar has a folded
   corner at the left (press: turn over), the title, and at the right the
   number of wires it holds and of strands it has waiting.  The bottom is
   its journal.  `who` names the resident behind it. *)
Definition look_surface_def:
  look_surface (w:int) (h:int) (active:bool) title who (nw:int) (ns:int) (nj:int) (at:int) =
    [ink c_dim; rc 2 2 (w + 2) (h + 2); ink c_ink; rc 0 0 w h;
     ink (if active then c_paper else c_face); rc 1 1 (isub w 1) 19;
     ink c_ink; rc 0 19 w 20;
     («poly», [1; 1; 15; 1; 1; 15], []);                           (* the corner *)
     ink (if active then c_ember else c_dark); («poly», [3; 3; 11; 3; 3; 11], []);
     ink (if active then c_ink else c_dark); fce 1; txt 22 5 title; fce 0;
     ink c_past; txt (26 + sw 1 title) 5 who] ++
    look_count (isub w 78) 5 0 nw ++ look_count (isub w 40) 5 1 ns ++
    [ink c_white; rc 1 20 (isub w 1) (isub h 13); ink c_ink; rc 0 (isub h 13) w (isub h 12)] ++
    look_strip 1 (isub h 12) (isub w 2) nj at ++ [ink 0]
End

Definition surface_shape_def:
  surface_shape (w:int) (h:int) =
    [(«R», [0; 0; w; h], ([] : mlstring list)); («R», [2; 2; w + 2; h + 2], []); («un», [], []); («fill», [], [])]
End

(* 0 nothing, 1 the bar (drag), 2 the corner (turn over), 3 wires, 4 strands,
   5 the journal strip, 6 the content, 7 the lower right (resize) *)
Definition surface_part_def:
  surface_part (w:int) (h:int) (x:int) (y:int) =
    if x < 0 ∨ w ≤ x ∨ y < 0 ∨ h ≤ y then (0:int)
    else if y < 20 then
      (if x + y < 17 then 2 else if isub w 82 ≤ x ∧ x < isub w 44 then 3
       else if isub w 44 ≤ x then 4 else 1)
    else if isub h 13 ≤ y then (if isub w 12 ≤ x then 7 else 5)
    else 6
End

(* which record of the strip is at x *)
Definition strip_at_def:
  strip_at (x:int) = idiv (isub x 5) 6
End

(* ---------- the back of a surface ---------- *)

Definition rows_def:
  (rows_ [] (x:int) (y:int) (c:int) = []) ∧
  (rows_ (s::ss) x y c = [ink c; txt x y s] ++ rows_ ss x (y + 13) c)
End

Definition pairs_rows_def:
  (pair_rows [] (x:int) (y:int) (xv:int) = []) ∧
  (pair_rows ((n, v)::r) x y xv =
     [ink c_past; txt x y n; ink c_ink; txt xv y v] ++ pair_rows r x (y + 13) xv)
End

(* theorems about the thing: name and status.  The status is text read from the image
   (prim theorems): «proved» only when HOL accepted the proof; anything else is said as it is. *)
Definition proof_rows_def:
  (proof_rows [] (x:int) (y:int) = []) ∧
  (proof_rows ((n, (st:mlstring))::r) x y =
     [ink (if st = «proved» then c_live else if st = «» then c_mid else c_wait);
      («oval», [x; y + 1; x + 8; y + 9], []); ink c_ink; txt (x + 13) y n;
      ink c_past;
      txt (x + 18 + sw 0 n) y (if st = «» then «not in the image» else st)] ++
     proof_rows r x (y + 13))
End

(* wires: what it holds; live or cut *)
Definition wire_rows_def:
  (wire_rows [] (x:int) (y:int) = []) ∧
  (wire_rows ((n, (live:int))::r) x y =
     [ink (if live = 1 then c_live else c_cut); rc x (y + 4) (x + 14) (y + 5);
      («oval», [x + 11; y + 1; x + 18; y + 8], []);
      ink (if live = 1 then c_ink else c_mid); txt (x + 24) y n] ++ wire_rows r x (y + 13))
End

Definition strand_rows_def:
  (strand_rows [] (x:int) (y:int) = []) ∧
  (strand_rows (s::r) x y =
     [ink c_wait; («foval», [x; y; x + 9; y + 9; 2], []); ink c_ink; txt (x + 15) y s] ++
     strand_rows r x (y + 13))
End

Definition head_def:
  head (x:int) (y:int) s = [ink c_ember; fce 1; txt x y s; fce 0; ink 0]
End

Definition len_def:
  (len [] = (0:int)) ∧
  (len (x::xs) = 1 + len xs)
End

(* The surface turned over, same size, same place.  Three columns: STATE and
   VERBS; CODE (the handler under the pointer, `sel`); WIRES, STRANDS and
   PROVED.  The journal strip is still along the bottom, with the record the
   knob is on read out above it. *)
Definition look_open_def:
  look_open (w:int) (h:int) title who state verbs code wires strands proofs (nj:int) (at:int) rec =
    [ink c_dim; rc 2 2 (w + 2) (h + 2); ink c_ink; rc 0 0 w h;
     ink c_ink; rc 1 1 (isub w 1) 19;
     ink c_paper; («poly», [1; 1; 15; 1; 1; 15], []); fce 1; txt 22 5 title; fce 0;
     ink c_mid; txt (26 + sw 1 title) 5 who;
     ink c_paper; rc 1 20 (isub w 1) (isub h 13);
     ink c_face; rc (idiv w 3) 24 (idiv w 3 + 1) (isub h 30);
     rc (idiv (2 * w) 3) 24 (idiv (2 * w) 3 + 1) (isub h 30)] ++
    head 8 26 «STATE» ++ pair_rows state 8 41 (8 + idiv w 8) ++
    head 8 (49 + 13 * len state) «VERBS» ++ rows_ verbs 8 (64 + 13 * len state) c_ink ++
    head (idiv w 3 + 8) 26 «CODE» ++ rows_ code (idiv w 3 + 8) 41 c_ink ++
    head (idiv (2 * w) 3 + 8) 26 «WIRES» ++ wire_rows wires (idiv (2 * w) 3 + 8) 41 ++
    head (idiv (2 * w) 3 + 8) (49 + 13 * len wires) «STRANDS» ++
    strand_rows strands (idiv (2 * w) 3 + 8) (64 + 13 * len wires) ++
    head (idiv (2 * w) 3 + 8) (72 + 13 * (len wires + len strands)) «WHAT IS PROVED» ++
    proof_rows proofs (idiv (2 * w) 3 + 8) (87 + 13 * (len wires + len strands)) ++
    [ink c_face; rc 1 (isub h 29) (isub w 1) (isub h 28); ink c_past; txt 8 (isub h 25) rec;
     ink c_ink; rc 0 (isub h 13) w (isub h 12)] ++
    look_strip 1 (isub h 12) (isub w 2) nj at ++ [ink 0]
End

(* ---------- moments, gates, wires, strands, branches, seats ---------- *)

(* a moment: a small card with the cut's ticks frozen on it; alive (it opens) *)
Definition look_moment_def:
  look_moment (x:int) (y:int) (sel:bool) name sub =
    [ink c_dim; rc (x + 2) (y + 2) (x + 46) (y + 34); ink c_ink; rc x y (x + 44) (y + 32);
     ink (if sel then c_ember else c_paper); rc (x + 1) (y + 1) (x + 43) (y + 31);
     ink c_ink; rc (x + 5) (y + 5) (x + 25) (y + 19); ink c_white; rc (x + 6) (y + 6) (x + 24) (y + 18);
     ink c_past; rc (x + 5) (y + 24) (x + 6) (y + 28); rc (x + 11) (y + 24) (x + 12) (y + 28);
     rc (x + 17) (y + 24) (x + 18) (y + 28); rc (x + 23) (y + 24) (x + 24) (y + 28);
     ink c_live; («oval», [x + 31; y + 21; x + 39; y + 29], []);
     ink c_white; rc (isub (x + 22) (idiv (sw 0 name) 2 + 3)) (y + 36) (x + 22 + idiv (sw 0 name) 2 + 4) (y + 49);
     ink c_ink; txt (isub (x + 22) (idiv (sw 0 name) 2)) (y + 38) name;
     ink c_white; txt (isub (x + 22) (idiv (sw 0 sub) 2)) (y + 52) sub; ink 0]
End

(* held outputs as envelopes in a row *)
Definition envelopes_def:
  (envelopes [] (x:int) (y:int) = []) ∧
  (envelopes (s::r) x y =
     [ink c_ink; rc x y (x + 26) (y + 17); ink c_white; rc (x + 1) (y + 1) (x + 25) (y + 16);
      ink c_ink; («line», [x; y; x + 13; y + 9; 1; 1], []); («line», [x + 13; y + 9; x + 25; y; 1; 1], []);
      ink c_ink; txt (x + 32) (y + 4) s] ++ envelopes r (x + 46 + sw 0 s) y)
End

(* the gate: a bar across the bottom of a desktop.  What waits is left of
   the bars; the world is to the right. *)
Definition look_gate_def:
  look_gate (w:int) held (released:int) (shut:bool) =
    [ink c_ink; rc 0 0 w 1; ink c_paper; rc 0 1 w 30;
     ink c_wait; fce 1; txt 8 10 (if shut then «HELD FOR THE WORLD» else «TO THE WORLD»); fce 0] ++
    envelopes held 170 7 ++
    [ink c_ink; rc (isub w 150) 3 (isub w 148) 28; rc (isub w 144) 3 (isub w 142) 28;
     rc (isub w 138) 3 (isub w 136) 28;
     ink (if shut then c_cut else c_live); rc (isub w 150) 14 (isub w 136) 17;
     ink c_past; txt (isub w 126) 10 (strcat «released » (int_to_str released)); ink 0]
End

(* a reference from (x0,y0) to (x1,y1): a line with a knob at the holder's
   end and a socket at the target's; cut, it stops half way *)
Definition look_wire_def:
  look_wire (x0:int) (y0:int) (x1:int) (y1:int) (live:bool) =
    (if live then
       [ink c_live; («line», [x0; y0; x1; y1; 2; 2], []);
        («oval», [isub x1 4; isub y1 4; x1 + 6; y1 + 6], [])]
     else
       [ink c_cut; («line», [x0; y0; idiv (x0 + x1) 2; idiv (y0 + y1) 2; 2; 2], []);
        («line», [isub (idiv (x0 + x1) 2) 4; isub (idiv (y0 + y1) 2) 4;
                  idiv (x0 + x1) 2 + 5; idiv (y0 + y1) 2 + 5; 2; 2], []);
        ink c_mid; («foval», [isub x1 4; isub y1 4; x1 + 6; y1 + 6; 2], [])]) ++
    [ink (if live then c_live else c_cut); («oval», [isub x0 3; isub y0 3; x0 + 5; y0 + 5], []); ink 0]
End

Definition look_strand_def:
  look_strand (x:int) (y:int) s =
    [ink c_ink; frrc x y (x + sw 0 s + 30) (y + 17) 8 1; ink c_paper;
     rrc (x + 1) (y + 1) (x + sw 0 s + 29) (y + 16) 7;
     ink c_wait; («foval», [x + 5; y + 4; x + 14; y + 13; 2], []); ink c_ink; txt (x + 20) (y + 4) s; ink 0]
End

(* the edge of one living desktop: a tab with its name; the chosen one is lit *)
Definition look_branch_def:
  look_branch (w:int) (h:int) name (chosen:bool) =
    [ink (if chosen then c_ember else c_ink); frc 0 0 w h; frc 1 1 (isub w 1) (isub h 1);
     rc 0 0 (sw 1 name + 20) 18; ink c_white; fce 1; txt 10 4 name; fce 0; ink 0]
End

(* another participant's pointer, with a name *)
Definition look_seat_def:
  look_seat (x:int) (y:int) (c:int) name =
    [ink c_white; («poly», [x; y; x + 12; y + 12; x + 5; y + 12; x; y + 17], []);
     ink c; («poly», [x + 1; y + 3; x + 9; y + 11; x + 4; y + 11; x + 1; y + 14], []);
     rrc (x + 10) (y + 14) (x + 20 + sw 0 name) (y + 28) 5;
     ink c_white; txt (x + 15) (y + 17) name; ink 0]
End

Definition seats_def:
  (seats [] (x:int) = []) ∧
  (seats ((n, (c:int))::r) x =
     [ink c; («oval», [x; 6; x + 9; 15], []); ink c_ink; txt (x + 13) 5 n] ++ seats r (x + 24 + sw 0 n))
End

(* the top of the screen: the mark; who is here; the machine's own journal *)
Definition look_trunk_def:
  look_trunk (w:int) present (nj:int) (at:int) clock =
    [ink c_paper; rc 0 0 w 20; ink c_ink; rc 0 20 w 21;
     ink c_ember; fce 1; txt 8 5 (implode [CHR 6]); fce 0] ++
    seats present 30 ++
    look_strip 260 4 (isub w 330) nj at ++
    [ink c_ink; txt (isub (isub w 10) (sw 0 clock)) 5 clock; ink 0]
End
