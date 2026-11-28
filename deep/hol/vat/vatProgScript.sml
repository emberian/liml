(*
  The vat program: a journaling input shim and an event loop, as CakeML
  abstract syntax.  It uses only primitive operations (no basis library), so
  the whole program is the list of declarations below.

  FFI calls (bytes in, bytes out; implemented in deep/vat/vat_ffi.c):
    jget  conf ""       array buf(64)  next journal record into buf, tag 1;
                                       tag 0 when the journal is exhausted
    recv  conf ""       array buf(64)  next live input into buf[1..]
    jput  conf record   array nil(0)   append the record to the journal
    emit  conf bytes    array nil(0)   an external effect

  A call with the empty array has exactly one well-formed reply (the empty
  one), so jput and emit are deterministic: only jget and recv bring
  information into the program.
*)
Theory vatProg
Ancestors
  ast
Libs
  preamble

Overload V[local] = “λx. Var (Short x)”
Overload N[local] = “λi. Lit (IntLit i)”
Overload W[local] = “λw. Lit (Word8 w)”
Overload Seq[local] = “λe1 e2. Let NONE e1 e2”
Overload Call[local] = “λf x. App Opapp [f; x]”

(* fun input u =
     (#(jget) "" buf;
      if buf[0] = 1w then ()
      else (#(recv) "" buf; buf[0] := 1w; #(jput) (string_of buf) nil)) *)
Definition input_body_def:
  input_body =
    Seq (App (FFI «jget») [Lit (StrLit «»); V «buf»])
      (If (App Equality [App Aw8sub [V «buf»; N 0]; W 1w])
          (Con NONE [])
          (Seq (App (FFI «recv») [Lit (StrLit «»); V «buf»])
            (Seq (App Aw8update [V «buf»; N 0; W 1w])
              (App (FFI «jput»)
                 [App CopyAw8Str [V «buf»; N 0; N 64]; V «nil»]))))
End

Definition shim_decs_def:
  shim_decs =
    [Dlet unknown_loc (Pvar «buf») (App Aw8alloc [N 64; W 0w]);
     Dlet unknown_loc (Pvar «nil») (App Aw8alloc [N 0; W 0w]);
     Dlet unknown_loc (Pvar «input») (Fun «u» input_body)]
End

(* The demonstration resident.  Its state is a closure st : word8 -> word8
   (a pipeline that each input extends) and a turn counter.

   fun show st n =
     (out[0] := word8 n; out[1] := word8 (n div 256);
      out[4] := st 0w; out[5] := st 1w; out[6] := st 2w; out[7] := st 3w;
      #(emit) (string_of out) nil)
   fun loop st n =
     (input ();
      let val opc = buf[1] val arg = buf[2]
          val st' = if opc = 43w then (fn x => st x + arg)
                    else if opc = 94w then (fn x => xor (st x) arg)
                    else if opc = 64w then (fn x => st (st x))
                    else st
      in show st' n; loop st' (n + 1) end)
   val () = loop (fn x => x) 0 *)
Definition show_body_def:
  show_body =
    Seq (App Aw8update [V «out»; N 0; App (FromTo IntT (WordT W8)) [V «n»]])
    (Seq (App Aw8update [V «out»; N 1;
            App (FromTo IntT (WordT W8)) [App (Arith Div IntT) [V «n»; N 256]]])
    (Seq (App Aw8update [V «out»; N 4; Call (V «st») (W 0w)])
    (Seq (App Aw8update [V «out»; N 5; Call (V «st») (W 1w)])
    (Seq (App Aw8update [V «out»; N 6; Call (V «st») (W 2w)])
    (Seq (App Aw8update [V «out»; N 7; Call (V «st») (W 3w)])
      (App (FFI «emit») [App CopyAw8Str [V «out»; N 0; N 8]; V «nil»]))))))
End

Definition loop_body_def:
  loop_body =
    Seq (Call (V «input») (Con NONE []))
    (Let (SOME «opc») (App Aw8sub [V «buf»; N 1])
    (Let (SOME «arg») (App Aw8sub [V «buf»; N 2])
    (Let (SOME «st2»)
       (If (App Equality [V «opc»; W 43w])
           (Fun «x» (App (Arith Add (WordT W8)) [Call (V «st») (V «x»); V «arg»]))
        (If (App Equality [V «opc»; W 94w])
           (Fun «x» (App (Arith Xor (WordT W8)) [Call (V «st») (V «x»); V «arg»]))
        (If (App Equality [V «opc»; W 64w])
           (Fun «x» (Call (V «st») (Call (V «st») (V «x»))))
           (V «st»))))
    (Seq (Call (Call (V «show») (V «st2»)) (V «n»))
      (Call (Call (V «loop») (V «st2»))
            (App (Arith Add IntT) [V «n»; N 1]))))))
End

Definition app_decs_def:
  app_decs =
    [Dlet unknown_loc (Pvar «out») (App Aw8alloc [N 8; W 0w]);
     Dlet unknown_loc (Pvar «show») (Fun «st» (Fun «n» show_body));
     Dletrec unknown_loc [(«loop», «st», Fun «n» loop_body)];
     (* the unit pattern fixes the result type of loop, which never returns *)
     Dlet unknown_loc (Pcon NONE [])
       (Call (Call (V «loop») (Fun «x» (V «x»))) (N 0))]
End

Definition vat_prog_def:
  vat_prog = shim_decs ++ app_decs
End
