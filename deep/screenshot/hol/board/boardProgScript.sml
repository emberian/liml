(*
  The board: one CakeML program that every vat of the demonstration
  interface runs.  board_prog = shim_decs ++ board_decs: the journaling input
  shim of vatProg, unchanged, and the event loop below.

  A vat is a source (harbor, rail) or the panel; which one is decided by the
  first message it consumes, so the role is in its journal.

  Records and messages (vatSys): the shim leaves in buf the 64-byte record
  of the message consumed,
      buf[1] sender   buf[4] tag   buf[5..7] arguments a1 a2 a3
  and every emit is a 61-byte message: destination vat, tag, arguments.

  State st (16 bytes, all zero at start):
      st[0] role      0 unconfigured, 1 source, 2 panel
    source:  st[1] value   st[2] revision   st[3] subscriber (0 none)
             st[4] the subscriber's epoch
    panel:   st[1] bound provider   st[2] epoch   st[3] cursor (last
             accepted revision)   st[4] headline value   st[5] click count
             st[6] headline provider

  Tags and what a turn does (every other case: no change, two null emits):
    1 CONFIG(role,v0)  only while unconfigured, role 1 or 2:
                       st[0] := role; a source also value := v0, revision := 1
    2 PUB(v)       source: value := v, revision + 1;
                   emit1 = to subscriber: DATA(epoch, revision', v)
    3 SUB(e)       source, only if it has no subscriber or e > the epoch it
                   holds: subscriber := sender, epoch := e;
                   emit1 = to sender: DATA(e, revision, value)
    4 POKE(e)      source, only if sender = subscriber and e = the epoch
                   held: revision + 1;
                   emit1 = to sender: DATA(e, revision', value)
    5 DATA(e,rev,v) panel, admitted iff sender = bound provider and
                   e = epoch and rev > cursor:
                   cursor := rev, headline := v, headline provider := sender;
                   emit2 = to 254: PATCH(clicks, sender, v, rev, epoch)
    6 CLICK(p)     panel: provider := p, epoch + 1, cursor := 0,
                   headline := 0, headline provider := 0, clicks + 1;
                   emit1 = to p: SUB(epoch');
                   emit2 = to 254: PATCH(clicks', 0, 0, 0, epoch')
    7 REFRESH      panel: emit1 = to bound provider: POKE(epoch)
    8 PATCH(clicks, provider, value, rev, epoch)   panel to the screen (254)

  Shape of a turn, the same whatever the input: read the record and the
  state at constant indices into variables; compute every new state byte
  and every message byte as a pure expression over those variables
  (constants, byte addition, equality, byte comparison, and/or, if); write
  them at constant indices; emit o1; emit o2; loop.  Exactly two emits of 61
  bytes per turn.  A null emit is 61 zero bytes (addressed to vat 0).
  Bytes 5.. of o1 and 7.. of o2 are never written and stay zero.

  Epochs, revisions and click counts are bytes, compared as numbers 0..255
  with no wrap-around rule: after a panel's 255th click its epoch wraps to 0
  and sources refuse its subscriptions; a revision that wraps is refused by
  the cursor.  Vat id 0 as subscriber means none.
*)
Theory boardProg
Ancestors
  ast vatProg
Libs
  preamble

Overload V[local] = “λx. Var (Short x)”
Overload N[local] = “λi. Lit (IntLit i)”
Overload W[local] = “λw. Lit (Word8 w)”
Overload Seq[local] = “λe1 e2. Let NONE e1 e2”
Overload Call[local] = “λf x. App Opapp [f; x]”
Overload Eq[local] = “λa b. App Equality [a; b]”
Overload Gtb[local] = “λa b. App (Test (Compare Gt) (WordT W8)) [a; b]”
Overload Inc[local] = “λa. App (Arith Add (WordT W8)) [a; W 1w]”
Overload And[local] = “λa b. Log Andalso a b”
Overload Or[local] = “λa b. Log Orelse a b”
Overload Get[local] = “λa i. App Aw8sub [V a; N i]”
Overload Put[local] = “λa i x. App Aw8update [V a; N i; V x]”

(* let x1 = e1 in ... let xn = en in b *)
Definition lets_def:
  lets [] b = b ∧
  lets ((x,e)::r) b = Let (SOME x) e (lets r b)
End

(* e1; ...; en; b *)
Definition seqs_def:
  seqs [] b = b ∧
  seqs (e::r) b = Let NONE e (seqs r b)
End

(* the record and the state, read before anything is written *)
Definition board_reads_def:
  board_reads =
    [(«src», Get «buf» 1); («tag», Get «buf» 4);
     («a1», Get «buf» 5); («a2», Get «buf» 6); («a3», Get «buf» 7);
     («role», Get «st» 0);
     («s1», Get «st» 1); («s2», Get «st» 2); («s3», Get «st» 3);
     («s4», Get «st» 4); («s5», Get «st» 5); («s6», Get «st» 6);
     («n2», Inc (V «s2»)); («n5», Inc (V «s5»))]
End

(* which case this turn is; at most one of cfg pub sub poke click refresh
   data holds *)
Definition board_flags_def:
  board_flags =
    [(«cfg», And (Eq (V «role») (W 0w))
               (And (Eq (V «tag») (W 1w))
                    (Or (Eq (V «a1») (W 1w)) (Eq (V «a1») (W 2w)))));
     («cfs», And (V «cfg») (Eq (V «a1») (W 1w)));
     («pub», And (Eq (V «role») (W 1w)) (Eq (V «tag») (W 2w)));
     (* a subscription is adopted only if there is none yet or its epoch is
        newer than the one held: delivery may reorder subscriptions *)
     («sub», And (Eq (V «role») (W 1w))
               (And (Eq (V «tag») (W 3w))
                    (Or (Eq (V «s3») (W 0w)) (Gtb (V «a1») (V «s4»)))));
     (* a poke is answered only for the held subscription *)
     («poke», And (Eq (V «role») (W 1w))
                (And (Eq (V «tag») (W 4w))
                (And (Eq (V «a1») (V «s4»)) (Eq (V «src») (V «s3»)))));
     («click», And (Eq (V «role») (W 2w)) (Eq (V «tag») (W 6w)));
     («refresh», And (Eq (V «role») (W 2w)) (Eq (V «tag») (W 7w)));
     (* the admission rule: bound route, current epoch, cursor strictly newer *)
     («data», And (Eq (V «role») (W 2w))
                (And (Eq (V «tag») (W 5w))
                (And (Eq (V «src») (V «s1»))
                (And (Eq (V «a1») (V «s2»))
                     (Gtb (V «a2») (V «s3»))))));
     («bump», Or (V «pub») (Or (V «poke») (V «click»)));
     («reply», Or (V «pub») (Or (V «sub») (V «poke»)));
     («patch», Or (V «click») (V «data»))]
End

(* the new state bytes r0..r6, the bytes e0..e4 of the first message and
   f0..f6 of the second *)
Definition board_news_def:
  board_news =
    [(«r0», If (V «cfg») (V «a1») (V «role»));
     («r1», If (V «cfs») (V «a2»)
              (If (V «pub») (V «a1») (If (V «click») (V «a1») (V «s1»))));
     («r2», If (V «cfs») (W 1w) (If (V «bump») (V «n2») (V «s2»)));
     («r3», If (V «sub») (V «src»)
              (If (V «click») (W 0w) (If (V «data») (V «a2») (V «s3»))));
     («r4», If (V «sub») (V «a1»)
              (If (V «click») (W 0w) (If (V «data») (V «a3») (V «s4»))));
     («r5», If (V «click») (V «n5») (V «s5»));
     («r6», If (V «click») (W 0w) (If (V «data») (V «src») (V «s6»)));
     («e0», If (V «pub») (V «s3»)
              (If (V «sub») (V «src») (If (V «poke») (V «src»)
              (If (V «click») (V «a1») (If (V «refresh») (V «s1») (W 0w))))));
     («e1», If (V «reply») (W 5w)
              (If (V «click») (W 3w) (If (V «refresh») (W 4w) (W 0w))));
     («e2», If (V «pub») (V «s4»)
              (If (V «sub») (V «a1») (If (V «poke») (V «a1»)
              (If (V «click») (V «n2») (If (V «refresh») (V «s2») (W 0w))))));
     («e3», If (V «pub») (V «n2»)
              (If (V «sub») (V «s2») (If (V «poke») (V «n2») (W 0w))));
     («e4», If (V «pub») (V «a1»)
              (If (V «sub») (V «s1») (If (V «poke») (V «s1») (W 0w))));
     («f0», If (V «patch») (W 254w) (W 0w));
     («f1», If (V «patch») (W 8w) (W 0w));
     («f2», If (V «click») (V «n5») (If (V «data») (V «s5») (W 0w)));
     («f3», If (V «data») (V «src») (W 0w));
     («f4», If (V «data») (V «a3») (W 0w));
     («f5», If (V «data») (V «a2») (W 0w));
     («f6», If (V «click») (V «n2») (If (V «data») (V «s2») (W 0w)))]
End

Definition board_writes_def:
  board_writes =
    [Put «st» 0 «r0»; Put «st» 1 «r1»; Put «st» 2 «r2»; Put «st» 3 «r3»;
     Put «st» 4 «r4»; Put «st» 5 «r5»; Put «st» 6 «r6»;
     Put «o1» 0 «e0»; Put «o1» 1 «e1»; Put «o1» 2 «e2»; Put «o1» 3 «e3»;
     Put «o1» 4 «e4»;
     Put «o2» 0 «f0»; Put «o2» 1 «f1»; Put «o2» 2 «f2»; Put «o2» 3 «f3»;
     Put «o2» 4 «f4»; Put «o2» 5 «f5»; Put «o2» 6 «f6»;
     App (FFI «emit») [App CopyAw8Str [V «o1»; N 0; N 61]; V «nil»];
     App (FFI «emit») [App CopyAw8Str [V «o2»; N 0; N 61]; V «nil»]]
End

(* fun loop u = (input (); <turn>; loop ()) *)
Definition board_loop_def:
  board_loop =
    Seq (Call (V «input») (Con NONE []))
      (lets (board_reads ++ board_flags ++ board_news)
         (seqs board_writes (Call (V «loop») (Con NONE []))))
End

Definition board_decs_def:
  board_decs =
    [Dlet unknown_loc (Pvar «st») (App Aw8alloc [N 16; W 0w]);
     Dlet unknown_loc (Pvar «o1») (App Aw8alloc [N 61; W 0w]);
     Dlet unknown_loc (Pvar «o2») (App Aw8alloc [N 61; W 0w]);
     Dletrec unknown_loc [(«loop», «u», board_loop)];
     (* the unit pattern fixes the result type of loop, which never returns *)
     Dlet unknown_loc (Pcon NONE []) (Call (V «loop») (Con NONE []))]
End

Definition board_prog_def:
  board_prog = shim_decs ++ board_decs
End

(* the program as one literal term *)
Theorem board_prog_eq =
  EVAL “board_prog”;
