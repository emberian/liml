(*
  netstore: the tables of a gate (design/NETSTORE.md section 7; PROTOCOL.md
  section 9, "across an untrusted boundary").

  A gate stands between this cluster and its peers.  A peer never sees a
  reference: it names an index of the table this gate keeps FOR THAT PEER.
  What a peer can reach is what was put in its table, by one of two acts:

    export   a resident of this cluster sent the peer a reference
    gift     another peer G, which holds index i of its own table here, asked
             that it be made available to this peer (a three-party handoff)

  This theory is those decisions as functions.  They do not read message
  bodies: a message here is a target, a list of references and opaque bytes;
  translating the references inside a Res value is the gate resident's.
*)
Theory nsGate
Ancestors
  mlstring integer words resBase
Libs
  preamble

(* a reference as this cluster's residents hold it *)
Datatype:
  lref = Local (num list) num num        (* a facet of a vat of this cluster: vat, facet, epoch *)
       | Far (char list) num             (* index i of the table peer P keeps for us *)
       | FarGift (char list) (char list) num   (* at exporter E: the gift (gifter, n) deposited for us *)
End

(* a reference as it crosses to a peer *)
Datatype:
  desc = Yours num                  (* index of the table YOU keep for me *)
       | Mine num                   (* index of the table I keep for you *)
       | Gift (char list) num       (* go to that peer: it holds a gift for you from me, number n *)
End

(* what crosses, one entry of the boundary log from one gate to another *)
Datatype:
  gop = GDeliver desc (desc list) (char list)     (* target, references carried, body *)
      | GProvide (char list) num num              (* recipient, gift number, index of YOUR table for me *)
      | GDrop num num                             (* I dropped index i of your table, having been sent it k times *)
End

(* the table kept for one peer *)
Datatype:
  gate = <| xexp : (num # (lref # num)) list ;      (* index -> what it is, times sent *)
            xnext : num ;                           (* indices are never reused *)
            xgift : ((char list # num) # lref) list ;   (* (gifter, number) -> what it is *)
            xgiven : num |>                         (* gifts this cluster has asked others to hold for the peer *)
End

Definition gate0_def:
  gate0 = <| xexp := []; xnext := 0; xgift := []; xgiven := 0 |>
End

Definition gate_of_def:
  gate_of gs p = case ALOOKUP gs p of NONE => gate0 | SOME g => g
End

Definition find_exp_def:
  (find_exp r [] = NONE) ∧
  (find_exp r ((i, (r1, k))::rest) = if r = r1 then SOME (i, k) else find_exp r rest)
End

(* give the peer a reference to r: the index it has, or a new one *)
Definition export_def:
  export g r =
    case find_exp r g.xexp of
      SOME (i, k) => ((g with xexp := aupd i (r, k + 1) g.xexp), i)
    | NONE => ((g with <| xexp := aupd g.xnext (r, 1) g.xexp; xnext := g.xnext + 1 |>), g.xnext)
End

(* A reference leaves for peer p.  Ours becomes an index of p's table.  One
   of p's own goes home as itself.  One that lives at a third peer e is
   handed off: e is asked to hold it for p, and p is told where to go.
   The result: the tables, what p is sent, and what other peers are sent. *)
Definition send_ref_def:
  send_ref gs p r =
    let g = gate_of gs p in
      case r of
        Local v f ep =>
          (let (g1, i) = export g r in SOME (aupd p g1 gs, Mine i, []))
      | Far e i =>
          if e = p then SOME (gs, Yours i, [])
          else SOME (aupd p (g with xgiven := g.xgiven + 1) gs, Gift e g.xgiven,
                     [(e, GProvide p g.xgiven i)])
      | FarGift e gf n => NONE          (* a gift not yet collected is not passed on: collect it first *)
End

Definition send_refs_def:
  (send_refs gs p [] = SOME (gs, [], [])) ∧
  (send_refs gs p (r::rs) =
     case send_ref gs p r of
       NONE => NONE
     | SOME (gs1, d, o1) =>
         (case send_refs gs1 p rs of
            NONE => NONE
          | SOME (gs2, ds, o2) => SOME (gs2, d :: ds, o1 ++ o2)))
End

(* a resident sends a message to something at peer p *)
Definition gate_out_def:
  gate_out gs p target refs body =
    case send_refs gs p refs of
      NONE => NONE
    | SOME (gs1, ds, others) =>
        (case target of
           Far e i => if e = p then SOME (gs1, (p, GDeliver (Yours i) ds body) :: others) else NONE
         | FarGift e gf n => if e = p then SOME (gs1, (p, GDeliver (Gift gf n) ds body) :: others) else NONE
         | Local v f ep => NONE)
End

(* what peer p means by a target: only what its table holds *)
Definition target_of_def:
  target_of g d =
    case d of
      Yours i => (case ALOOKUP g.xexp i of NONE => NONE | SOME (r, k) => SOME r)
    | Gift gf n => ALOOKUP g.xgift (gf, n)
    | Mine i => NONE
End

(* a reference arriving from peer p *)
Definition recv_ref_def:
  recv_ref g p d =
    case d of
      Mine i => SOME (Far p i)
    | Yours i => (case ALOOKUP g.xexp i of NONE => NONE | SOME (r, k) => SOME r)
    | Gift e n => SOME (FarGift e p n)
End

Definition recv_refs_def:
  (recv_refs g p [] = SOME []) ∧
  (recv_refs g p (d::ds) =
     case recv_ref g p d of
       NONE => NONE
     | SOME r =>
         (case recv_refs g p ds of
            NONE => NONE
          | SOME rs => SOME (r :: rs)))
End

Datatype:
  gin = Deliver lref (lref list) (char list)     (* hand this to the cluster *)
      | Wait                                     (* the gift it names has not been deposited yet: keep the entry *)
      | Refuse                                   (* it names nothing this peer was given *)
      | Done                                     (* a table changed; nothing to deliver *)
End

(* an entry of peer p's boundary log arrives *)
Definition gate_in_def:
  gate_in gs p entry =
    let g = gate_of gs p in
      case entry of
        GDeliver d ds body =>
          (case target_of g d of
             NONE => (gs, (case d of Gift gf n => Wait | Yours i => Refuse | Mine i => Refuse))
           | SOME t =>
               (case recv_refs g p ds of
                  NONE => (gs, Refuse)
                | SOME rs => (gs, Deliver t rs body)))
      | GProvide rcp n i =>
          (* p may give away only what p itself was given *)
          (case ALOOKUP g.xexp i of
             NONE => (gs, Refuse)
           | SOME (r, k) =>
               (let gr = gate_of gs rcp in
                  (aupd rcp (gr with xgift := aupd (p, n) r gr.xgift) gs, Done)))
      | GDrop i k =>
          (case ALOOKUP g.xexp i of
             NONE => (gs, Done)
           | SOME (r, sent) =>
               (* the peer has seen k of the times it was sent: if that is all of them the entry goes *)
               if sent ≤ k then (aupd p (g with xexp := adel i g.xexp) gs, Done)
               else (aupd p (g with xexp := aupd i (r, nsub sent k) g.xexp) gs, Done))
End

(* cutting a peer off: its table is emptied; indices are not reused, so
   nothing it holds names anything again *)
Definition sever_def:
  sever gs p = aupd p ((gate_of gs p) with <| xexp := []; xgift := [] |>) gs
End
