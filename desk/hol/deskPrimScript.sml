(*
  UNBUILT (no HOL on the machine this was written on; desk/BUILD-QUEUE.md).

  The toolbox in ROM: the graphics and the look, as library functions of the
  resident language (`prim f (...)`, res/hol/FRAGMENT.md).  This theory only
  converts between Res values and the types of qdDraw and tbLook, and names
  the functions.  In Res:

    type op    = str * int list * str list                -- a picture opcode (qdDraw)
    type pic   = op list
    type entry = int * int * int * int * int * pic * pic  -- id, parent, x, y, hidden, shape, picture
    type item  = str * int * int                          -- label, command key, flags (tbLook)
*)
Theory deskPrim
Ancestors
  arithmetic list rich_list pair option integer mlstring resBase resSyntax resText resCodec
  qdRow qdRegion qdPict qdSurf qdText qdFont qdDraw tbLook lvLook

(* ---------- from Res values ---------- *)

Definition rv_list_def:
  (rv_list (VCon nm args) =
     case args of
       [VTup [h; t]] => h :: rv_list t
     | _ => []) ∧
  (rv_list _ = [])
Termination
  WF_REL_TAC ‘measure rv_size’ >> rw[] >> simp[fetch "resSyntax" "rv_size_def"]
End

Definition rv_int_def:
  (rv_int (VInt i) = i) ∧
  (rv_int _ = (0:int))
End

Definition rv_str_def:
  (rv_str (VStr s) = s) ∧
  (rv_str _ = «»)
End

Definition rv_ints_def:
  rv_ints v = MAP rv_int (rv_list v)
End

Definition rv_strs_def:
  rv_strs v = MAP rv_str (rv_list v)
End

Definition rv_op_def:
  rv_op v =
    case v of
      VTup [n; a; s] => (rv_str n, rv_ints a, rv_strs s)
    | _ => («», [], [])
End

Definition rv_ops_def:
  rv_ops v = MAP rv_op (rv_list v)
End

Definition rv_entry_def:
  rv_entry v =
    case v of
      VTup [i; p; x; y; hd; sh; pc] =>
        (i2n (rv_int i), i2n (rv_int p), rv_int x, rv_int y, rv_int hd ≠ 0,
         rv_ops sh, rv_ops pc)
    | _ => ((0:num), (0:num), (0:int), (0:int), T, [], [])
End

Definition rv_tbl_def:
  rv_tbl v = MAP rv_entry (rv_list v)
End

Definition rv_item_def:
  rv_item v =
    case v of
      VTup [s; k; f] => (rv_str s, rv_int k, rv_int f)
    | _ => («», (0:int), (0:int))
End

Definition rv_items_def:
  rv_items v = MAP rv_item (rv_list v)
End

Definition rv_ss_def:
  rv_ss v = case v of VTup [a; b] => (rv_str a, rv_str b) | _ => («», «»)
End

Definition rv_si_def:
  rv_si v = case v of VTup [a; b] => (rv_str a, rv_int b) | _ => («», (0:int))
End

(* ---------- to Res values ---------- *)

Definition mk_list_def:
  (mk_list [] = VCon «Nil» []) ∧
  (mk_list (x::xs) = VCon «Cons» [VTup [x; mk_list xs]])
End

Definition mk_op_def:
  mk_op (n, a, s) = VTup [VStr n; mk_list (MAP (λi. VInt i) a); mk_list (MAP (λt. VStr t) s)]
End

Definition mk_ops_def:
  mk_ops ops = mk_list (MAP mk_op ops)
End

Definition mk_line_def:
  mk_line cs = VStr (implode (MAP (λc. CHR c) cs))
End

Definition a_def:
  (a_ [] (k:num) = VInt 0) ∧
  (a_ (x::xs) k = if k = 0 then x else a_ xs (nsub k 1))
End

Definition ai_def:
  ai args (k:num) = rv_int (a_ args k)
End

Definition ab_def:
  ab args (k:num) ⇔ rv_int (a_ args k) ≠ 0
End

Definition as_def:
  as_ args (k:num) = rv_str (a_ args k)
End

(* ---------- device records ---------- *)

Definition byte_def:
  byte s (i:num) = if i < strlen s then ORD (strsub s i) else 0
End

Definition u16_def:
  u16 s (i:num) = byte s i + 256 * byte s (i + 1)
End

(* machine input event (design/MACHINE.md section 5).  The record is `2, port, kind, bytes`
   and a resident is told `device (port, kind, bytes)`, so the bytes begin after the kind:
   mods u8, x u16, y u16, code u16, ch u32, t u64.  The seat is mods DIV 64. *)
Definition ev_of_def:
  ev_of s =
    VTup [VInt (n2i (byte s 0)); VInt (n2i (u16 s 1)); VInt (n2i (u16 s 3));
          VInt (n2i (u16 s 5)); VInt (n2i (u16 s 7 + 65536 * u16 s 9))]
End

(* machine sound: op 2 NOTE voice wave hz u16 ms u16 vol, as a `ref Port` for port 4 is told *)
Definition note_bytes_def:
  note_bytes (v:int) (wv:int) (hz:int) (ms:int) (vol:int) =
    implode [CHR 2; CHR (i2n v); CHR (i2n wv); CHR (i2n hz MOD 256); CHR (i2n hz DIV 256);
             CHR (i2n ms MOD 256); CHR (i2n ms DIV 256); CHR (i2n vol)]
End

(* ---------- text, for residents that show code, values and journals ---------- *)

Definition split_nl_def:
  (split_nl [] cur = [implode (REVERSE cur)]) ∧
  (split_nl (c::cs) cur =
     if ORD c = 10 then implode (REVERSE cur) :: split_nl cs [] else split_nl cs (c::cur))
End

Definition is_pre_def:
  (is_pre [] cs ⇔ T) ∧
  (is_pre (p::ps) [] ⇔ F) ∧
  (is_pre (p::ps) (c::cs) ⇔ p = c ∧ is_pre ps cs)
End

(* the text before the first occurrence of p; all of it when there is none *)
Definition upto_def:
  (upto_ p [] acc = REVERSE acc) ∧
  (upto_ p (c::cs) acc = if is_pre p (c::cs) then REVERSE acc else upto_ p cs (c::acc))
End

Definition clip_def:
  clip_ (n:num) s = if strlen s ≤ n then s else strcat (implode (TAKE n (explode s))) «..»
End

Definition input_name_def:
  input_name (k:num) =
    if k = 1 then «press» else if k = 2 then «release» else if k = 3 then «move»
    else if k = 4 then «key» else if k = 5 then «key up» else if k = 6 then «wheel» else «input»
End

Definition port_name_def:
  port_name (p:num) =
    if p = 0 then «system» else if p = 1 then «video» else if p = 2 then «input»
    else if p = 3 then «clock» else if p = 4 then «sound» else if p = 5 then «store»
    else if p = 6 then «pram» else if p = 7 then «network» else if p = 8 then «serial»
    else strcat «port » (num_to_str p)
End

(* a journal record (design/MACHINE.md section 2), said in a line *)
Definition rec_text_def:
  rec_text r =
    case explode r of
      [] => «»
    | (c::r1) =>
        if ORD c = 2 then
          (case r1 of
             (p::k::bytes) =>
               if ORD p = 2 then
                 (let b = implode bytes in
                    concat [input_name (ORD k); « at »; num_to_str (u16 b 1); «,»; num_to_str (u16 b 3);
                            (if ORD k = 4 then strcat «  key » (num_to_str (u16 b 7)) else «»);
                            «  seat »; num_to_str (byte b 0 DIV 64)])
               else if ORD p = 0 ∧ ORD k = 1 then «the machine started»
               else concat [port_name (ORD p); « event »; num_to_str (ORD k)]
           | _ => «device»)
        else if ORD c = 1 then
          (case dec_vid r1 of
             NONE => «?»
           | SOME (sender, r2) =>
               (case dec_num r2 of
                  NONE => «?»
                | SOME (idx, r3) =>
                    (case dec_vid r3 of
                       NONE => «?»
                     | SOME (dest, r4) =>
                         (case dec_nums 4 r4 of
                            SOME ([col; stream; part; parts], payload) =>
                              if parts = 0 then «a rebuild frame»
                              else if parts ≠ 1 then
                                concat [«from »; show_vid sender; «  part »; num_to_str part; « of »; num_to_str parts]
                              else
                                (case dec_msg dest payload of
                                   SOME (Msg t sel arg slot) =>
                                     concat [«from »; (if NULL sender then «the world» else show_vid sender);
                                             «  »; sel; « »; clip_ 60 (show_v arg)]
                                 | NONE => «not a message»)
                          | _ => «?»))))
        else «?»
End

(* a frame held at a branch.s gate: where it was going and what it says *)
Definition held_text_def:
  held_text dest b =
    if dest = «» then
      concat [port_name (byte b 0); « »; num_to_str (byte b 1); «  »; num_to_str (nsub (strlen b) 2); « bytes»]
    else
      (case dec_msg [] (explode b) of
         SOME (Msg t sel arg slot) => concat [sel; « »; clip_ 24 (show_v arg); « to »; dest]
       | NONE => strcat «to » dest)
End

(* a reference as data to read: its vat, its facet number, its interface.  Nothing here makes one. *)
Definition ref_parts_def:
  ref_parts v =
    case v of
      VRef vat f ep ifc => VTup [VStr (show_vid vat); VInt (n2i f); VStr ifc]
    | _ => VTup [VStr «»; VInt (isub 0 1); VStr «»]
End

(* every reference inside a value, each as ref_parts gives it *)
Definition rv_refs_def:
  (rv_refs (VRef vat f ep ifc) = [VTup [VStr (show_vid vat); VInt (n2i f); VStr ifc]]) ∧
  (rv_refs (VCon c vs) = rv_refs_l vs) ∧
  (rv_refs (VTup vs) = rv_refs_l vs) ∧
  (rv_refs (VRec fs) = rv_refs_f fs) ∧
  (rv_refs v = []) ∧
  (rv_refs_l [] = []) ∧
  (rv_refs_l (v::vs) = rv_refs v ++ rv_refs_l vs) ∧
  (rv_refs_f [] = []) ∧
  (rv_refs_f ((n, v)::fs) = rv_refs v ++ rv_refs_f fs)
End

(* ---------- the table of prims ---------- *)

Definition ext_prim_def:
  desk_prim nm args =
    (* the compositor *)
    if nm = «frame» then
      SOME (VStr (desk_frame (ai args 0) (ai args 1) (i2n (ai args 2))
                             (rv_tbl (a_ args 3)) (rv_tbl (a_ args 4))))
    else if nm = «full» then
      SOME (VStr (desk_full (ai args 0) (ai args 1) (i2n (ai args 2)) (rv_tbl (a_ args 3))))
    else if nm = «hit» then
      (case desk_hit (rv_tbl (a_ args 0)) (ai args 1) (ai args 2) of
         NONE => SOME (VTup [VInt (isub 0 1); VInt 0; VInt 0])
       | SOME (i, lx, ly) => SOME (VTup [VInt (n2i i); VInt lx; VInt ly]))
    else if nm = «ev» then SOME (ev_of (as_ args 0))
    else if nm = «note» then
      SOME (VStr (note_bytes (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ai args 4)))
    else if nm = «mark» then SOME (VStr (implode [CHR 6]))
    else if nm = «lines» then SOME (mk_list (MAP (λl. VStr l) (split_nl (explode (as_ args 0)) [])))
    else if nm = «upto» then SOME (VStr (implode (upto_ (explode (as_ args 1)) (explode (as_ args 0)) [])))
    else if nm = «starts» then
      SOME (VInt (if is_pre (explode (as_ args 1)) (explode (as_ args 0)) then 1 else 0))
    else if nm = «clip» then SOME (VStr (clip_ (i2n (ai args 1)) (as_ args 0)))
    else if nm = «rec_text» then SOME (VStr (rec_text (as_ args 0)))
    else if nm = «held_text» then SOME (VStr (held_text (as_ args 0) (as_ args 1)))
    else if nm = «ref_parts» then SOME (ref_parts (a_ args 0))
    else if nm = «refs» then SOME (mk_list (rv_refs (a_ args 0)))
    else if nm = «bytes» then SOME (VStr (implode (MAP (λi. CHR (i2n i MOD 256)) (rv_ints (a_ args 0)))))
    else if nm = «sel_colour» then SOME (VInt 11189247)
    else if nm = «glyph» then SOME (VStr (implode [CHR (i2n (ai args 0))]))
    (* text *)
    else if nm = «str_width» then
      SOME (VInt (n2i (str_width (i2n (ai args 0)) (as_ args 1))))
    else if nm = «char_at» then
      SOME (VInt (n2i (char_at (face (i2n (ai args 0))) (codes (explode (as_ args 1))) (ai args 2))))
    else if nm = «wrap» then
      SOME (mk_list (MAP mk_line (wrap (face (i2n (ai args 0))) (i2n (ai args 1))
                                       (codes (explode (as_ args 2))))))
    (* the look *)
    else if nm = «look_desk» then SOME (mk_ops (look_desk (ai args 0) (ai args 1)))
    else if nm = «look_win» then
      SOME (mk_ops (look_win (ai args 0) (ai args 1) (ab args 2) (ai args 3) (ai args 4)
                             (as_ args 5) (as_ args 6)))
    else if nm = «win_shape» then SOME (mk_ops (win_shape (ai args 0) (ai args 1) (ai args 2)))
    else if nm = «win_part» then
      SOME (VInt (win_part (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ai args 4)))
    else if nm = «look_button» then
      SOME (mk_ops (look_button (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ai args 4)
                                (ab args 5) (as_ args 6)))
    else if nm = «look_check» then
      SOME (mk_ops (look_check (ai args 0) (ai args 1) (ab args 2) (ai args 3) (as_ args 4)))
    else if nm = «look_radio» then
      SOME (mk_ops (look_radio (ai args 0) (ai args 1) (ab args 2) (ai args 3) (as_ args 4)))
    else if nm = «look_vscroll» then
      SOME (mk_ops (look_vscroll (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ai args 4)
                                 (ab args 5) (ai args 6)))
    else if nm = «look_field» then
      SOME (mk_ops (look_field (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ab args 4)))
    else if nm = «bevel» then
      SOME (mk_ops (bevel (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ab args 4)))
    else if nm = «look_icon» then
      SOME (mk_ops (look_icon (ai args 0) (ai args 1) (ai args 2) (ab args 3) (as_ args 4)))
    (* the living look *)
    else if nm = «look_surface» then
      SOME (mk_ops (look_surface (ai args 0) (ai args 1) (ab args 2) (as_ args 3) (as_ args 4)
                                 (ai args 5) (ai args 6) (ai args 7) (ai args 8)))
    else if nm = «surface_shape» then SOME (mk_ops (surface_shape (ai args 0) (ai args 1)))
    else if nm = «surface_part» then
      SOME (VInt (surface_part (ai args 0) (ai args 1) (ai args 2) (ai args 3)))
    else if nm = «strip_at» then SOME (VInt (strip_at (ai args 0)))
    else if nm = «look_open» then
      SOME (mk_ops (look_open (ai args 0) (ai args 1) (as_ args 2) (as_ args 3)
                              (MAP rv_ss (rv_list (a_ args 4))) (rv_strs (a_ args 5)) (rv_strs (a_ args 6))
                              (MAP rv_si (rv_list (a_ args 7))) (rv_strs (a_ args 8))
                              (MAP rv_ss (rv_list (a_ args 9))) (ai args 10) (ai args 11) (as_ args 12)))
    else if nm = «look_moment» then
      SOME (mk_ops (look_moment (ai args 0) (ai args 1) (ab args 2) (as_ args 3) (as_ args 4)))
    else if nm = «look_gate» then
      SOME (mk_ops (look_gate (ai args 0) (rv_strs (a_ args 1)) (ai args 2) (ab args 3)))
    else if nm = «look_wire» then
      SOME (mk_ops (look_wire (ai args 0) (ai args 1) (ai args 2) (ai args 3) (ab args 4)))
    else if nm = «look_strand» then SOME (mk_ops (look_strand (ai args 0) (ai args 1) (as_ args 2)))
    else if nm = «look_branch» then
      SOME (mk_ops (look_branch (ai args 0) (ai args 1) (as_ args 2) (ab args 3)))
    else if nm = «look_seat» then
      SOME (mk_ops (look_seat (ai args 0) (ai args 1) (ai args 2) (as_ args 3)))
    else if nm = «look_trunk» then
      SOME (mk_ops (look_trunk (ai args 0) (MAP rv_si (rv_list (a_ args 1))) (ai args 2) (ai args 3) (as_ args 4)))
    else if nm = «look_menubar» then
      SOME (mk_ops (look_menubar (ai args 0) (rv_strs (a_ args 1)) (ai args 2) (as_ args 3)))
    else if nm = «bar_hit» then SOME (VInt (bar_hit (rv_strs (a_ args 0)) 18 0 (ai args 1)))
    else if nm = «bar_x» then SOME (VInt (bar_x (rv_strs (a_ args 0)) 18 (ai args 1)))
    else if nm = «look_menu» then SOME (mk_ops (look_menu (rv_items (a_ args 0)) (ai args 1)))
    else if nm = «menu_shape» then SOME (mk_ops (menu_shape (rv_items (a_ args 0))))
    else if nm = «menu_hit» then SOME (VInt (menu_hit (rv_items (a_ args 0)) 2 0 (ai args 1)))
    else if nm = «menu_w» then SOME (VInt (menu_w (rv_items (a_ args 0))))
    else if nm = «menu_h» then SOME (VInt (menu_h (rv_items (a_ args 0))))
    else NONE
End

Definition ext_prim_ty_def:
  desk_prim_ty nm =
    if nm = «frame» then SOME «(int * int * int * (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list * (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list) -> str»
    else if nm = «full» then SOME «(int * int * int * (int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list) -> str»
    else if nm = «hit» then SOME «((int * int * int * int * int * (str * int list * str list) list * (str * int list * str list) list) list * int * int) -> (int * int * int)»
    else if nm = «ev» then SOME «str -> (int * int * int * int * int)»
    else if nm = «note» then SOME «(int * int * int * int * int) -> str»
    else if nm = «mark» then SOME «unit -> str»
    else if nm = «lines» then SOME «str -> str list»
    else if nm = «upto» then SOME «(str * str) -> str»
    else if nm = «starts» then SOME «(str * str) -> int»
    else if nm = «clip» then SOME «(str * int) -> str»
    else if nm = «rec_text» then SOME «str -> str»
    else if nm = «held_text» then SOME «(str * str) -> str»
    else if nm = «ref_parts» then SOME «value -> (str * int * str)»
    else if nm = «refs» then SOME «value -> (str * int * str) list»
    else if nm = «bytes» then SOME «int list -> str»
    else if nm = «sel_colour» then SOME «unit -> int»
    else if nm = «glyph» then SOME «int -> str»
    else if nm = «str_width» then SOME «(int * str) -> int»
    else if nm = «char_at» then SOME «(int * str * int) -> int»
    else if nm = «wrap» then SOME «(int * int * str) -> str list»
    else if nm = «look_desk» then SOME «(int * int) -> (str * int list * str list) list»
    else if nm = «look_win» then SOME «(int * int * int * int * int * str * str) -> (str * int list * str list) list»
    else if nm = «win_shape» then SOME «(int * int * int) -> (str * int list * str list) list»
    else if nm = «win_part» then SOME «(int * int * int * int * int) -> int»
    else if nm = «look_button» then SOME «(int * int * int * int * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_check» then SOME «(int * int * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_radio» then SOME «(int * int * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_vscroll» then SOME «(int * int * int * int * int * int * int) -> (str * int list * str list) list»
    else if nm = «look_field» then SOME «(int * int * int * int * int) -> (str * int list * str list) list»
    else if nm = «bevel» then SOME «(int * int * int * int * int) -> (str * int list * str list) list»
    else if nm = «look_icon» then SOME «(int * int * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_surface» then SOME «(int * int * int * str * str * int * int * int * int) -> (str * int list * str list) list»
    else if nm = «surface_shape» then SOME «(int * int) -> (str * int list * str list) list»
    else if nm = «surface_part» then SOME «(int * int * int * int) -> int»
    else if nm = «strip_at» then SOME «int -> int»
    else if nm = «look_open» then SOME «(int * int * str * str * (str * str) list * str list * str list * (str * int) list * str list * (str * str) list * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_moment» then SOME «(int * int * int * str * str) -> (str * int list * str list) list»
    else if nm = «look_gate» then SOME «(int * str list * int * int) -> (str * int list * str list) list»
    else if nm = «look_wire» then SOME «(int * int * int * int * int) -> (str * int list * str list) list»
    else if nm = «look_strand» then SOME «(int * int * str) -> (str * int list * str list) list»
    else if nm = «look_branch» then SOME «(int * int * str * int) -> (str * int list * str list) list»
    else if nm = «look_seat» then SOME «(int * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_trunk» then SOME «(int * (str * int) list * int * int * str) -> (str * int list * str list) list»
    else if nm = «look_menubar» then SOME «(int * str list * int * str) -> (str * int list * str list) list»
    else if nm = «bar_hit» then SOME «(str list * int) -> int»
    else if nm = «bar_x» then SOME «(str list * int) -> int»
    else if nm = «look_menu» then SOME «((str * int * int) list * int) -> (str * int list * str list) list»
    else if nm = «menu_shape» then SOME «(str * int * int) list -> (str * int list * str list) list»
    else if nm = «menu_hit» then SOME «((str * int * int) list * int) -> int»
    else if nm = «menu_w» then SOME «(str * int * int) list -> int»
    else if nm = «menu_h» then SOME «(str * int * int) list -> int»
    else NONE
End
