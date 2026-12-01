(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: the wire form of values and messages (design/PROTOCOL.md section 3).
  A value is a tagged tree; code and syntax travel as text (resText).  The
  decoder is untyped: it yields a value or nothing.  Typing what arrived is
  vcheck (resCheck), called by `accept` before a value reaches a strand.
*)
Theory resCodec
Ancestors
  mlstring integer resBase resSyntax resText
Libs
  preamble resTermLib

Definition enc_v_def:
  (enc_v (VInt i) = CHR 0 :: (if ilt i 0 then CHR 1 else CHR 0) :: enc_num (i2n i)) ∧
  (enc_v (VStr s) = CHR 1 :: enc_str s) ∧
  (enc_v (VCon c vs) = CHR 2 :: (enc_str c ++ enc_num (LENGTH vs) ++ enc_vs vs)) ∧
  (enc_v (VTup vs) = CHR 3 :: (enc_num (LENGTH vs) ++ enc_vs vs)) ∧
  (enc_v (VRec fs) = CHR 4 :: (enc_num (LENGTH fs) ++ enc_fs fs)) ∧
  (enc_v (VRef vat f ep ifc) =
     CHR 5 :: (enc_vid vat ++ enc_num f ++ enc_num ep ++ enc_str ifc)) ∧
  (enc_v (VSel i m) = CHR 6 :: (enc_str i ++ enc_str m)) ∧
  (enc_v (VAst e) = CHR 7 :: enc_str (pp_item e)) ∧
  (enc_v (VCode cls ds) = CHR 8 :: (enc_str cls ++ enc_str (pp_prog ds))) ∧
  (enc_v (VClo env p b) = CHR 9 :: (enc_num (LENGTH env) ++ enc_fs env ++ enc_str (pp 0 (EFn p b)))) ∧
  (enc_v (VFn f vs) = CHR 10 :: (enc_str f ++ enc_num (LENGTH vs) ++ enc_vs vs)) ∧
  (enc_vs [] = []) ∧
  (enc_vs (v::vs) = enc_v v ++ enc_vs vs) ∧
  (enc_fs [] = []) ∧
  (enc_fs ((n, v)::fs) = enc_str n ++ enc_v v ++ enc_fs fs)
End

(* the first argument bounds the depth; LENGTH of the input is enough *)
Definition dec_v_def:
  (dec_v 0 cs = NONE) ∧
  (dec_v (SUC k) cs =
     case cs of
       [] => NONE
     | (c::r) =>
         if ORD c = 0 then
           (case r of
              [] => NONE
            | (sg::r2) =>
                (case dec_num r2 of
                   NONE => NONE
                 | SOME (n, r3) =>
                     SOME (VInt (if ORD sg = 1 then isub 0 (n2i n) else n2i n), r3)))
         else if ORD c = 1 then
           (case dec_str r of NONE => NONE | SOME (s, r2) => SOME (VStr s, r2))
         else if ORD c = 2 then
           (case dec_str r of
              NONE => NONE
            | SOME (cn, r2) =>
                (case dec_num r2 of
                   NONE => NONE
                 | SOME (n, r3) =>
                     (case dec_vs k n r3 of
                        NONE => NONE
                      | SOME (vs, r4) => SOME (VCon cn vs, r4))))
         else if ORD c = 3 then
           (case dec_num r of
              NONE => NONE
            | SOME (n, r2) =>
                (case dec_vs k n r2 of
                   NONE => NONE
                 | SOME (vs, r3) => SOME (VTup vs, r3)))
         else if ORD c = 4 then
           (case dec_num r of
              NONE => NONE
            | SOME (n, r2) =>
                (case dec_fs k n r2 of
                   NONE => NONE
                 | SOME (fs, r3) => SOME (VRec fs, r3)))
         else if ORD c = 5 then
           (case dec_vid r of
              NONE => NONE
            | SOME (vat, r2) =>
                (case dec_num r2 of
                   NONE => NONE
                 | SOME (f, r3) =>
                     (case dec_num r3 of
                        NONE => NONE
                      | SOME (ep, r4) =>
                          (case dec_str r4 of
                             NONE => NONE
                           | SOME (ifc, r5) => SOME (VRef vat f ep ifc, r5)))))
         else if ORD c = 6 then
           (case dec_str r of
              NONE => NONE
            | SOME (i, r2) =>
                (case dec_str r2 of
                   NONE => NONE
                 | SOME (m, r3) => SOME (VSel i m, r3)))
         else if ORD c = 7 then
           (case dec_str r of
              NONE => NONE
            | SOME (s, r2) =>
                (let (e, err) = parse_exp s in
                   if err = «» then SOME (VAst e, r2) else NONE))
         else if ORD c = 8 then
           (case dec_str r of
              NONE => NONE
            | SOME (cls, r2) =>
                (case dec_str r2 of
                   NONE => NONE
                 | SOME (s, r3) =>
                     (let (ds, err) = parse_items s in
                        if err = «» then SOME (VCode cls ds, r3) else NONE)))
         else if ORD c = 9 then
           (case dec_num r of
              NONE => NONE
            | SOME (n, r2) =>
                (case dec_fs k n r2 of
                   NONE => NONE
                 | SOME (env, r3) =>
                     (case dec_str r3 of
                        NONE => NONE
                      | SOME (s, r4) =>
                          (let (e, err) = parse_exp s in
                             if err = «» then
                               (case e of
                                  EFn p b => SOME (VClo env p b, r4)
                                | _ => NONE)
                             else NONE))))
         else if ORD c = 10 then
           (case dec_str r of
              NONE => NONE
            | SOME (f, r2) =>
                (case dec_num r2 of
                   NONE => NONE
                 | SOME (n, r3) =>
                     (case dec_vs k n r3 of
                        NONE => NONE
                      | SOME (vs, r4) => SOME (VFn f vs, r4))))
         else NONE) ∧
  (dec_vs 0 (n:num) cs = NONE) ∧
  (dec_vs (SUC k) n cs =
     if n = 0 then SOME ([], cs)
     else
       (case dec_v k cs of
          NONE => NONE
        | SOME (v, r) =>
            (case dec_vs k (nsub n 1) r of
               NONE => NONE
             | SOME (vs, r2) => SOME (v::vs, r2)))) ∧
  (dec_fs 0 (n:num) cs = NONE) ∧
  (dec_fs (SUC k) n cs =
     if n = 0 then SOME ([], cs)
     else
       (case dec_str cs of
          NONE => NONE
        | SOME (nm, r) =>
            (case dec_v k r of
               NONE => NONE
             | SOME (v, r2) =>
                 (case dec_fs k (nsub n 1) r2 of
                    NONE => NONE
                  | SOME (fs, r3) => SOME ((nm, v)::fs, r3)))))
Termination
  fuel_tac
End

Definition dfuel_def:
  dfuel cs = 2 * LENGTH cs + 4
End

(* ---- messages ---- *)

(* the part of a message after the frame header: facet, epoch, selector, argument, slot *)
Definition enc_msg_def:
  enc_msg (f:num) (ep:num) sel arg slot =
    enc_num f ++ enc_num ep ++ enc_str sel ++ enc_v arg ++
    (case slot of NONE => [CHR 0] | SOME s => CHR 1 :: enc_v s)
End

Definition dec_msg_def:
  dec_msg vat cs =
    case dec_num cs of
      NONE => NONE
    | SOME (f, r1) =>
        (case dec_num r1 of
           NONE => NONE
         | SOME (ep, r2) =>
             (case dec_str r2 of
                NONE => NONE
              | SOME (sel, r3) =>
                  (case dec_v (dfuel r3) r3 of
                     NONE => NONE
                   | SOME (arg, r4) =>
                       (case r4 of
                          [] => NONE
                        | (c::r5) =>
                            if ORD c = 0 then SOME (Msg (VRef vat f ep «») sel arg NONE)
                            else
                              (case dec_v (dfuel r5) r5 of
                                 NONE => NONE
                               | SOME (s, r6) => SOME (Msg (VRef vat f ep «») sel arg (SOME s)))))))
End

(* cut a payload into pieces of at most n characters *)
Definition chunks_def:
  (chunks 0 (n:num) cs = [cs]) ∧
  (chunks (SUC k) n cs =
     if LENGTH cs ≤ n then [cs] else TAKE n cs :: chunks k n (DROP n cs))
End

Definition frame_max_def:
  frame_max = (3000:num)
End

(* ---- values as text, for people ---- *)

Definition show_vid_def:
  show_vid (p : num list) = str_join «.» (MAP num_to_str p)
End

Definition show_v_def:
  (show_v (VInt i) = int_to_str i) ∧
  (show_v (VStr s) = pp_str s) ∧
  (show_v (VCon c vs) =
     case vs of
       [] => if c = «Nil» then «[]» else c
     | [VTup [a; b]] =>
         if c = «Cons» then concat [«[»; str_join «, » (show_v a :: show_tl b); «]»]
         else concat [c; « (»; show_v a; «, »; show_v b; «)»]
     | (v::r) => concat [c; « »; show_v v]) ∧
  (show_v (VTup vs) = concat [«(»; str_join «, » (show_vs vs); «)»]) ∧
  (show_v (VRec fs) = concat [«{»; str_join «, » (show_fs fs); «}»]) ∧
  (show_v (VClo env p b) = «<fn>») ∧
  (show_v (VFn f vs) = concat [«<fun »; f; «>»]) ∧
  (show_v (VRef vat f ep ifc) =
     concat [«<»; ifc; « »; show_vid vat; «/»; num_to_str f;
             (if ep = 0 then «» else strcat «@» (num_to_str ep)); «>»]) ∧
  (show_v (VSel i m) = concat [«#»; i; «.»; m]) ∧
  (show_v (VAst e) = concat [«<| »; pp_item e; « |>»]) ∧
  (show_v (VCode cls ds) = concat [«<code »; cls; «>»]) ∧
  (show_tl (VInt i) = []) ∧
  (show_tl (VStr s) = []) ∧
  (show_tl (VCon c vs) =
     case vs of
       [VTup [a; b]] => show_v a :: show_tl b
     | _ => []) ∧
  (show_tl (VTup vs) = []) ∧
  (show_tl (VRec fs) = []) ∧
  (show_tl (VClo env p b) = []) ∧
  (show_tl (VFn f vs) = []) ∧
  (show_tl (VRef vat f ep ifc) = []) ∧
  (show_tl (VSel i m) = []) ∧
  (show_tl (VAst e) = []) ∧
  (show_tl (VCode cls ds) = []) ∧
  (show_vs [] = []) ∧
  (show_vs (v::vs) = show_v v :: show_vs vs) ∧
  (show_fs [] = []) ∧
  (show_fs ((n, v)::fs) = concat [n; « = »; show_v v] :: show_fs fs)
End
