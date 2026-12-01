(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res, the resident language machine: arithmetic outside the derived
  fragment, association lists, decimal numbers, and the wire encoding of
  numbers, vat ids and strings (PROTOCOL.md section 2: seven bits per byte,
  low group first; a vat id is its length then each element).

  Every Definition in res/hol is written in the fragment of FRAGMENT.md, so
  that res/derive renders it as CakeML and the translator accepts it.  The
  six definitions marked PRIMITIVE use HOL operators outside the fragment;
  the derived program takes them from res/derive/prelude.cml.
*)
Theory resBase
Ancestors
  mlstring integer words
Libs
  preamble

(* ---- PRIMITIVE: outside the fragment, supplied by the prelude ---- *)

Definition nsub_def:
  nsub (a:num) (b:num) = a - b
End

Definition isub_def:
  isub (a:int) (b:int) = a - b
End

Definition idiv_def:
  idiv (a:int) (b:int) = a / b
End

Definition imod_def:
  imod (a:int) (b:int) = a % b
End

Definition ilt_def:
  ilt (a:int) (b:int) ⇔ a < b
End

Definition ile_def:
  ile (a:int) (b:int) ⇔ a ≤ b
End

Definition n2i_def:
  n2i (n:num) = (&n):int
End

Definition i2n_def:
  i2n (i:int) = Num (ABS i)
End

Definition band_def:
  band (a:num) (b:num) = w2n ((n2w a : word64) && n2w b)
End

Definition bor_def:
  bor (a:num) (b:num) = w2n ((n2w a : word64) || n2w b)
End

Definition bxor_def:
  bxor (a:num) (b:num) = w2n ((n2w a : word64) ⊕ n2w b)
End

Definition shl_def:
  shl (a:num) (n:num) = w2n ((n2w a : word64) << n)
End

Definition shr_def:
  shr (a:num) (n:num) = w2n ((n2w a : word64) >>> n)
End

(* ---- lists ---- *)

Definition nth_def:
  (nth n [] = NONE) ∧
  (nth n (x::xs) = if n = 0 then SOME x else nth (nsub n 1) xs)
End

Definition aupd_def:
  (aupd k v [] = [(k,v)]) ∧
  (aupd k v ((k1,v1)::r) = if k = k1 then (k,v)::r else (k1,v1)::aupd k v r)
End

Definition adel_def:
  (adel k [] = []) ∧
  (adel k ((k1,v1)::r) = if k = k1 then r else (k1,v1)::adel k r)
End

Definition zip_def:
  (zip [] ys = []) ∧
  (zip (x::xs) [] = []) ∧
  (zip (x::xs) (y::ys) = (x,y)::zip xs ys)
End

Definition opt_all_def:
  (opt_all [] = SOME []) ∧
  (opt_all (x::xs) =
     case x of
       NONE => NONE
     | SOME y => (case opt_all xs of NONE => NONE | SOME ys => SOME (y::ys)))
End

(* ---- characters and decimal numbers ---- *)

Definition is_digit_def:
  is_digit c ⇔ 48 ≤ ORD c ∧ ORD c ≤ 57
End

Definition is_alpha_def:
  is_alpha c ⇔ (65 ≤ ORD c ∧ ORD c ≤ 90) ∨ (97 ≤ ORD c ∧ ORD c ≤ 122) ∨ ORD c = 95
End

Definition is_upper_def:
  is_upper c ⇔ 65 ≤ ORD c ∧ ORD c ≤ 90
End

Definition is_space_def:
  is_space c ⇔ ORD c = 32 ∨ ORD c = 10 ∨ ORD c = 13 ∨ ORD c = 9
End

Definition ndigs_def:
  (ndigs 0 (n:num) acc = acc) ∧
  (ndigs (SUC k) n acc =
     if n < 10 then CHR (48 + n) :: acc
     else ndigs k (n DIV 10) (CHR (48 + n MOD 10) :: acc))
End

Definition num_to_str_def:
  num_to_str n = implode (ndigs (n + 1) n [])
End

Definition int_to_str_def:
  int_to_str i =
    if ilt i 0 then strcat «~» (num_to_str (i2n i)) else num_to_str (i2n i)
End

Definition digs_num_def:
  (digs_num acc [] = acc) ∧
  (digs_num acc (c::cs) = digs_num (acc * 10 + nsub (ORD c) 48) cs)
End

Definition clt_def:
  (clt [] [] = F) ∧
  (clt [] (b::ys) = T) ∧
  (clt (a::xs) [] = F) ∧
  (clt (a::xs) (b::ys) =
     if ORD a < ORD b then T else if ORD b < ORD a then F else clt xs ys)
End

Definition str_lt_def:
  str_lt a b = clt (explode a) (explode b)
End

Definition join_def:
  (join sep [] = []) ∧
  (join sep [x] = [x]) ∧
  (join sep (x::y::r) = x :: sep :: join sep (y::r))
End

Definition str_join_def:
  str_join sep l = concat (join sep l)
End

(* ---- the wire: numbers, vat ids, strings, as character lists ---- *)

Definition enc_num_f_def:
  (enc_num_f 0 (n:num) = [CHR (n MOD 128)]) ∧
  (enc_num_f (SUC k) n =
     if n < 128 then [CHR n]
     else CHR (128 + n MOD 128) :: enc_num_f k (n DIV 128))
End

Definition enc_num_def:
  enc_num n = enc_num_f n n
End

Definition dec_num_def:
  (dec_num [] = NONE) ∧
  (dec_num (c::cs) =
     if ORD c < 128 then SOME (ORD c, cs)
     else case dec_num cs of
            NONE => NONE
          | SOME (n, rest) => SOME (nsub (ORD c) 128 + 128 * n, rest))
End

Definition dec_nums_def:
  (dec_nums 0 cs = SOME ([], cs)) ∧
  (dec_nums (SUC k) cs =
     case dec_num cs of
       NONE => NONE
     | SOME (n, rest) =>
         (case dec_nums k rest of
            NONE => NONE
          | SOME (ns, rest2) => SOME (n::ns, rest2)))
End

Definition enc_vid_def:
  enc_vid (p : num list) = enc_num (LENGTH p) ++ FLAT (MAP enc_num p)
End

Definition dec_vid_def:
  dec_vid cs =
    case dec_num cs of
      NONE => NONE
    | SOME (n, rest) => dec_nums n rest
End

Definition take_n_def:
  (take_n 0 cs = SOME ([], cs)) ∧
  (take_n (SUC k) cs =
     case cs of
       [] => NONE
     | (c::r) =>
         (case take_n k r of
            NONE => NONE
          | SOME (a, b) => SOME (c::a, b)))
End

Definition enc_str_def:
  enc_str s = enc_num (strlen s) ++ explode s
End

Definition dec_str_def:
  dec_str cs =
    case dec_num cs of
      NONE => NONE
    | SOME (n, rest) =>
        (case take_n n rest of
           NONE => NONE
         | SOME (a, b) => SOME (implode a, b))
End

(* the round trips the codec theorems (resProofScript.sml, T7) start from *)

Theorem dec_enc_num:
  ∀n rest. dec_num (enc_num n ++ rest) = SOME (n, rest)
Proof
  (* UNBUILT.  By complete induction on n through enc_num_f k n with n ≤ k:
     n < 128 is one byte below 128; otherwise the head byte is ≥ 128 and
     the tail encodes n DIV 128 < n, and n = n MOD 128 + 128 * (n DIV 128). *)
  cheat
QED

Theorem dec_enc_vid:
  ∀p rest. dec_vid (enc_vid p ++ rest) = SOME (p, rest)
Proof
  (* UNBUILT.  dec_enc_num for the length, then induction on p. *)
  cheat
QED

Theorem dec_enc_str:
  ∀s rest. dec_str (enc_str s ++ rest) = SOME (s, rest)
Proof
  (* UNBUILT.  dec_enc_num, then take_n (LENGTH l) (l ++ rest) = SOME (l, rest). *)
  cheat
QED
