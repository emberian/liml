(*
  The board's turn as a pure function: what one vat of the demonstration
  interface does with one 64-byte record.  This is the specification of the
  CakeML program board_prog (boardProg), written so that it can also be
  handed to a generic "pure turn function => vat" construction.

  board_turn s r = (s', [m1; m2]): the new state and the two 61-byte
  messages emitted, in order.  Total: a record shorter than 8 bytes changes
  nothing and emits two null messages.  The layout of records, states and
  messages is described at the head of boardProgScript.sml.
*)
Theory boardTurn
Ancestors
  words list
Libs
  preamble

Datatype:
  board_state = <| s0 : word8; s1 : word8; s2 : word8; s3 : word8;
                   s4 : word8; s5 : word8; s6 : word8 |>
End

Definition board_s0_def:
  board_s0 = <| s0 := 0w; s1 := 0w; s2 := 0w; s3 := 0w;
                s4 := 0w; s5 := 0w; s6 := 0w |>
End

Definition board_null_def:
  board_null = REPLICATE 61 (0w:word8)
End

Definition board_turn_def:
  board_turn (s:board_state) (r:word8 list) =
    case r of
    | (t0::src::i0::i1::tag::a1::a2::a3::rest) =>
        let role = s.s0; n2 = s.s2 + 1w; n5 = s.s5 + 1w;
            cfg = (role = 0w ∧ tag = 1w ∧ (a1 = 1w ∨ a1 = 2w));
            cfs = (cfg ∧ a1 = 1w);
            pub = (role = 1w ∧ tag = 2w);
            (* adopted only if none yet or newer than the epoch held *)
            sub = (role = 1w ∧ tag = 3w ∧ (s.s3 = 0w ∨ w2n a1 > w2n s.s4));
            (* answered only for the held subscription *)
            poke = (role = 1w ∧ tag = 4w ∧ a1 = s.s4 ∧ src = s.s3);
            click = (role = 2w ∧ tag = 6w);
            refresh = (role = 2w ∧ tag = 7w);
            (* the admission rule: bound route, current epoch, newer cursor *)
            data = (role = 2w ∧ tag = 5w ∧ src = s.s1 ∧ a1 = s.s2 ∧
                    w2n a2 > w2n s.s3);
            bump = (pub ∨ poke ∨ click);
            reply = (pub ∨ sub ∨ poke);
            patch = (click ∨ data)
        in
          (<| s0 := if cfg then a1 else role;
              s1 := if cfs then a2 else if pub then a1
                    else if click then a1 else s.s1;
              s2 := if cfs then 1w else if bump then n2 else s.s2;
              s3 := if sub then src else if click then 0w
                    else if data then a2 else s.s3;
              s4 := if sub then a1 else if click then 0w
                    else if data then a3 else s.s4;
              s5 := if click then n5 else s.s5;
              s6 := if click then 0w else if data then src else s.s6 |>,
           [[if pub then s.s3 else if sub then src else if poke then src
             else if click then a1 else if refresh then s.s1 else 0w;
             if reply then 5w else if click then 3w
             else if refresh then 4w else 0w;
             if pub then s.s4 else if sub then a1 else if poke then a1
             else if click then n2 else if refresh then s.s2 else 0w;
             if pub then n2 else if sub then s.s2
             else if poke then n2 else 0w;
             if pub then a1 else if sub then s.s1
             else if poke then s.s1 else 0w] ++ REPLICATE 56 0w;
            [if patch then 254w else 0w;
             if patch then 8w else 0w;
             if click then n5 else if data then s.s5 else 0w;
             if data then src else 0w;
             if data then a3 else 0w;
             if data then a2 else 0w;
             if click then n2 else if data then s.s2 else 0w]
            ++ REPLICATE 54 0w])
    | _ => (s, [board_null; board_null])
End

(* the messages emitted on a list of records, oldest first *)
Definition board_run_def:
  board_run s [] = [] ∧
  board_run s (r::rs) =
    let (s', out) = board_turn s r in out ++ board_run s' rs
End

Theorem board_turn_two:
  ∃m1 m2. SND (board_turn s r) = [m1; m2] ∧ LENGTH m1 = 61 ∧ LENGTH m2 = 61
Proof
  simp[board_turn_def] >> rpt (CASE_TAC >> simp[board_null_def])
QED
