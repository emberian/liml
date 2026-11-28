Theory generativeDemandSyntax
Ancestors arithmetic

(* Slot numbers are de Bruijn indices. A demand starts a block, whereas
   its three possible continuations inhabit the ways grammar. *)
Datatype:
  gd_tree = GDDemand num num gd_tree
          | GDFinish num num
          | GDFollow num num gd_tree
          | GDInspect num num gd_tree gd_tree
End

Definition gd_authored_def:
  gd_authored block (GDDemand k p r) = (block /\ gd_authored F r) /\
  gd_authored block (GDFinish k p) = ~block /\
  gd_authored block (GDFollow k p b) = (~block /\ gd_authored T b) /\
  gd_authored block (GDInspect k p l r) =
    (~block /\ gd_authored F l /\ gd_authored F r)
End

Definition gd_authored_block_def:
  gd_authored_block t = gd_authored T t
End
Definition gd_authored_ways_def:
  gd_authored_ways t = gd_authored F t
End
