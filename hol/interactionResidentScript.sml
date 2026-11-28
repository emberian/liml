Theory interactionResident
Ancestors list alist option pair arithmetic

(* A request quotes the entire exposed port. Atoms carry a constructor and
   its finite, ordered fields. A wire may hide or identify constructors,
   but its caller must still provide the fields of the chosen inner branch. *)
Datatype: rr_port = RRPort num bool ((num # num) list)
End
Datatype: rr_msg = RRMsg rr_port num (num list)
End
Datatype: rr_node = RRNode num bool ((num # num # num) list)
End
Datatype: rr_view = RRView num ((num # num # num) list)
End

Definition rr_signature_def:
  rr_signature (RRNode name event edges) =
    RRPort name event (MAP (λ(k,a,p). (k,a)) edges)
End
Definition rr_name_def:
  rr_name (RRNode name event edges) = name
End
Definition rr_reply_def:
  rr_reply n (RRMsg expect tag fields) =
    case n of RRNode name event edges =>
      if expect = rr_signature n then
        (case ALOOKUP edges tag of NONE => NONE | SOME (arity,dest) =>
          if LENGTH fields = arity then SOME dest else NONE)
      else NONE
End
Definition rr_offer_def:
  rr_offer code pc = OPTION_MAP rr_signature (oEL pc code)
End
Definition rr_advance_def:
  rr_advance code pc msg = OPTION_BIND (oEL pc code) (λn. rr_reply n msg)
End
Definition rr_node_ok_def:
  rr_node_ok bound (RRNode name event edges) <=>
    ALL_DISTINCT (MAP FST edges) /\ EVERY (λ(k,a,p). p < bound) edges
End
Definition rr_valid_def:
  rr_valid code <=> code <> [] /\ EVERY (rr_node_ok (LENGTH code)) code
End

(* All uses of the total fallback in compiled code are excluded by
   rr_compatible. Reification always calls the preflighting rr_mount. *)
Definition rr_branch_def:
  rr_branch (edges : (num # num # num) list) tag =
    case ALOOKUP edges tag of NONE => (0,0) | SOME v => v
End
Definition rr_link_def:
  rr_link width edges (tag,wpc) =
    (FST (rr_branch edges tag), SND (rr_branch edges tag) * width + wpc)
End
Definition rr_mapped_def:
  rr_mapped width (RRNode n event edges) (RRView outer routes) =
    RRNode outer event (MAP (λ(k,d). (k,rr_link width edges d)) routes)
End
Definition rr_expose_def:
  rr_expose (RRNode n event edges) (RRView outer routes) =
    RRPort outer event (MAP (λ(k,tag,wpc). (k,FST (rr_branch edges tag))) routes)
End
Definition rr_route_def:
  rr_route n v (RRMsg expect tag fields) =
    case (n,v) of (RRNode name event edges,RRView outer routes) =>
      if expect = rr_expose n v then
        (case ALOOKUP routes tag of NONE => NONE | SOME (inner,wpc) =>
          case ALOOKUP edges inner of NONE => NONE | SOME (arity,pc) =>
            if LENGTH fields = arity then SOME (RRMsg (rr_signature n) inner fields,wpc)
            else NONE)
      else NONE
End
Definition rr_compatible_def:
  rr_compatible width (RRNode n event edges) (RRView outer routes) <=>
    ALL_DISTINCT (MAP FST routes) /\
    EVERY (λ(k,tag,wpc). IS_SOME (ALOOKUP edges tag) /\ wpc < width) routes
End
Definition rr_row_def:
  rr_row width n table =
    case ALOOKUP table (rr_name n) of
      NONE => RRNode 0 T [] | SOME v => rr_mapped width n v
End
Definition rr_pair_ok_def:
  rr_pair_ok width n table <=>
    ALL_DISTINCT (MAP FST table) /\
    case ALOOKUP table (rr_name n) of NONE => F | SOME v => rr_compatible width n v
End
Definition rr_compile_def:
  rr_compile code wire =
    FLAT (MAP (λn. MAP (rr_row (LENGTH wire) n) wire) code)
End
Definition rr_mountable_def:
  rr_mountable code wire <=>
    rr_valid code /\ wire <> [] /\
    EVERY (λn. EVERY (rr_pair_ok (LENGTH wire) n) wire) code
End
Definition rr_mount_def:
  rr_mount code wire = if rr_mountable code wire then SOME (rr_compile code wire) else NONE
End
Definition rr_install_def:
  rr_install code [] = (if rr_valid code then SOME code else NONE) /\
  rr_install code (w::ws) = OPTION_BIND (rr_mount code w) (λc. rr_install c ws)
End

Theorem rr_signature_mapped:
  rr_signature (rr_mapped width n v) = rr_expose n v
Proof
  Cases_on `n` >> Cases_on `v` >>
  simp[rr_mapped_def,rr_signature_def,rr_expose_def,MAP_MAP_o,combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[FORALL_PROD,rr_link_def]
QED
