Theory guardedQueryWritePacket
Ancestors guardedQueryWrite vatWire foliationSettlement fiberEvidence list

(* This is the released owner's encoder, including its evidence bit vector.
   The added query guard does not change any word in opcode 12. *)
Theorem gqw_wire_settlement:
  mode < 2 /\ EVERY (λd. LENGTH d = 5) ds /\ EVERY (λf. LENGTH f = 8) facts ==>
  vat_wire (12::mode::w::a::k::e::w'::a'::k'::e'::(if active then 1 else 0)::
    base::ver::LENGTH ds::LENGTH facts::(FLAT ds ++ FLAT facts)) =
  1 :: regraft_fiber (mode = 0) ds facts [w;a;k;e] [w';a';k';e'] base ver active ::
       demand_mask ds facts
Proof
  strip_tac >> simp[wire_settlement,gqw_packet_decision,mask_ready_def]
QED

Theorem gqw_write_from_released_gate:
  mode < 2 /\ EVERY (λd. LENGTH d = 5) ds /\ EVERY (λf. LENGTH f = 8) facts ==>
  let packet = vat_wire (12::mode::w::a::k::e::w'::a'::k'::e'::(if active then 1 else 0)::
                 base::ver::LENGTH ds::LENGTH facts::(FLAT ds ++ FLAT facts)) in
  FST (gqw_run (mode = 0) ds facts (frozen,start,[w;a;k;e],base)
         (at,finish,used,proof,query) lookup [w';a';k';e'] active (ver,old,archive)) =
     gqw_decide (EL 1 packet) frozen at lookup used query
Proof
  strip_tac >> simp[gqw_wire_settlement,gqw_run_def]
QED

val _ = List.app (fn (name,th) => if null (hyp th) then () else raise Fail name)
  (DB.thms "guardedQueryWritePacket");
