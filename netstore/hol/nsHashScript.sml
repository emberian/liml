(*
  netstore: SHA-256 (FIPS 180-4) on lists of bytes, in the fragment res/derive
  renders (res/hol/FRAGMENT.md).  A byte is a char, a 32-bit word a num below
  2^32.  The bit operations are resBase's (word64 underneath).

  sha256 : char list -> char list     (32 bytes)

  Tested against the standard vectors by netstore/run/test.cml.
*)
Theory nsHash
Ancestors
  mlstring integer words resBase
Libs
  preamble

Definition w32_def:
  w32 (n:num) = n MOD 4294967296
End

Definition rotr_def:
  rotr x n = bor (shr x n) (w32 (shl x (nsub 32 n)))
End

Definition sha_ch_def:
  sha_ch e f g = bxor (band e f) (band (bxor e 4294967295) g)
End

Definition sha_maj_def:
  sha_maj a b c = bxor (bxor (band a b) (band a c)) (band b c)
End

Definition bsig0_def:
  bsig0 a = bxor (bxor (rotr a 2) (rotr a 13)) (rotr a 22)
End

Definition bsig1_def:
  bsig1 e = bxor (bxor (rotr e 6) (rotr e 11)) (rotr e 25)
End

Definition ssig0_def:
  ssig0 x = bxor (bxor (rotr x 7) (rotr x 18)) (shr x 3)
End

Definition ssig1_def:
  ssig1 x = bxor (bxor (rotr x 17) (rotr x 19)) (shr x 10)
End

Definition sha_k_def:
  sha_k =
    ([1116352408; 1899447441; 3049323471; 3921009573; 961987163; 1508970993; 2453635748; 2870763221;
     3624381080; 310598401; 607225278; 1426881987; 1925078388; 2162078206; 2614888103; 3248222580;
     3835390401; 4022224774; 264347078; 604807628; 770255983; 1249150122; 1555081692; 1996064986;
     2554220882; 2821834349; 2952996808; 3210313671; 3336571891; 3584528711; 113926993; 338241895;
     666307205; 773529912; 1294757372; 1396182291; 1695183700; 1986661051; 2177026350; 2456956037;
     2730485921; 2820302411; 3259730800; 3345764771; 3516065817; 3600352804; 4094571909; 275423344;
     430227734; 506948616; 659060556; 883997877; 958139571; 1322822218; 1537002063; 1747873779;
     1955562222; 2024104815; 2227730452; 2361852424; 2428436474; 2756734187; 3204031479; 3329325298] : num list)
End

Definition sha_h0_def:
  sha_h0 =
    ([1779033703; 3144134277; 1013904242; 2773480762; 1359893119; 2600822924; 528734635; 1541459225] : num list)
End

(* the n-th element, 0 beyond the end *)
Definition el0_def:
  (el0 n [] = (0:num)) ∧
  (el0 n (x::xs) = if n = 0 then x else el0 (nsub n 1) xs)
End

(* one round: the working variables a..h, the round constant, the schedule word *)
Definition sha_step_def:
  sha_step st k w =
    case st of
      (a::b::c::d::e::f::g::h::r) =>
        (let t1 = w32 (h + bsig1 e + sha_ch e f g + k + w) in
         let t2 = w32 (bsig0 a + sha_maj a b c) in
           [w32 (t1 + t2); a; b; c; w32 (d + t1); e; f; g])
    | _ => st
End

(* rounds 0..15: the schedule is the block's own words *)
Definition sha_first_def:
  (sha_first st [] ws = st) ∧
  (sha_first st (k::ks) ws =
     case ws of
       [] => st
     | (w::wr) => sha_first (sha_step st k w) ks wr)
End

(* rounds 16..63: win holds the sixteen latest schedule words, newest first *)
Definition sha_rest_def:
  (sha_rest st [] win = st) ∧
  (sha_rest st (k::ks) win =
     let w = w32 (ssig1 (el0 1 win) + el0 6 win + ssig0 (el0 14 win) + el0 15 win) in
       sha_rest (sha_step st k w) ks (w :: TAKE 15 win))
End

Definition words_be_def:
  (words_be (a::b::c::d::r) =
     (ORD a * 16777216 + ORD b * 65536 + ORD c * 256 + ORD d) :: words_be r) ∧
  (words_be _ = [])
End

Definition add_w_def:
  (add_w [] ys = []) ∧
  (add_w (x::xs) ys =
     case ys of
       [] => []
     | (y::yr) => w32 (x + y) :: add_w xs yr)
End

Definition sha_block_def:
  sha_block h blk =
    let ws = words_be blk in
    let st = sha_rest (sha_first h (TAKE 16 sha_k) ws) (DROP 16 sha_k) (REVERSE ws) in
      add_w h st
End

Definition sha_blocks_def:
  (sha_blocks 0 h cs = h) ∧
  (sha_blocks (SUC n) h cs = sha_blocks n (sha_block h (TAKE 64 cs)) (DROP 64 cs))
End

Definition zeros_def:
  (zeros 0 = []) ∧
  (zeros (SUC k) = CHR 0 :: zeros k)
End

(* n as k bytes, most significant first *)
Definition be_bytes_def:
  (be_bytes 0 (n:num) = []) ∧
  (be_bytes (SUC k) n = be_bytes k (n DIV 256) ++ [CHR (n MOD 256)])
End

Definition sha_pad_def:
  sha_pad cs =
    let l = LENGTH cs in
      cs ++ [CHR 128] ++ zeros ((nsub 119 (l MOD 64)) MOD 64) ++ be_bytes 8 (l * 8)
End

Definition sha256_def:
  sha256 cs =
    let p = sha_pad cs in
      FLAT (MAP (be_bytes 4) (sha_blocks (LENGTH p DIV 64) sha_h0 p))
End

Definition hex_digit_def:
  hex_digit (n:num) = if n < 10 then CHR (48 + n) else CHR (87 + n)
End

Definition hex_of_def:
  (hex_of [] = []) ∧
  (hex_of (c::cs) = hex_digit (ORD c DIV 16) :: hex_digit (ORD c MOD 16) :: hex_of cs)
End
