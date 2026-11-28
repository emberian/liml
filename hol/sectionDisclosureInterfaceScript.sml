Theory sectionDisclosureInterface
Ancestors sectionDisclosure sectionDisclosureDialogue list pair combin

(* Python's METHODS order fixes the local citation's last word. The first
   three words are the subscriber's public world, view root and format tag.
   They are fixed by the installed interface throughout a query dialogue. *)
Definition sdi_method_def:
  sdi_method (SDSlot i) = 0n /\ sdi_method (SDMember a) = 1 /\
  sdi_method (SDReading a) = 2 /\ sdi_method (SDOrigin a) = 3 /\
  sdi_method (SDStep a i) = 4
End
Definition sdi_installed_def:
  sdi_installed methods q <=> MEM (sdi_method q) methods
End
Definition sdi_reply_def:
  sdi_reply (world:num) (root:num) (tag:num) rows q =
    (sd_read rows q,world,root,tag,sdi_method q)
End

Theorem sdi_adaptive_exact:
  (!q. sdi_installed methods q ==> sd_read left q = sd_read right q) <=>
  !choose fuel. sdd_allowed (sdi_installed methods) choose ==>
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag left) choose [] =
     sdd_play fuel (sdi_installed methods) (sdi_reply world root tag right) choose []
Proof
  pure_rewrite_tac[GSYM sdd_full_abstraction] >> simp[sdi_reply_def]
QED

Theorem sdi_all_methods:
  sdi_installed [0;1;2;3;4] q
Proof Cases_on `q` >> simp[sdi_installed_def,sdi_method_def]
QED

(* The publicly enumerable roster includes its order and its length.
   No comparison of private storage representations is made here. *)
Theorem sdi_complete_interface:
  sd_equal left right <=>
  !choose fuel. sdd_allowed (sdi_installed [0;1;2;3;4]) choose ==>
    sdd_play fuel (sdi_installed [0;1;2;3;4]) (sdi_reply world root tag left) choose [] =
    sdd_play fuel (sdi_installed [0;1;2;3;4]) (sdi_reply world root tag right) choose []
Proof pure_rewrite_tac[GSYM sdi_adaptive_exact] >> simp[sdi_all_methods,sd_public_equal]
QED
