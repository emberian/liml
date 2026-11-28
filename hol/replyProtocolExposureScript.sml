Theory replyProtocolExposure
Ancestors replyProtocolObservation replyProtocolCut replyProtocol dependentFrameDemand
          residentCalculus list pred_set

(* The support includes both consumed inputs and the next observable head,
   whose term or type can introduce a new premise at exactly this cut. *)
Theorem rpr_exposed_at_cut:
  rpo_describe G vs p xs = SOME (event,demands) ==>
  (rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs) = RPOOpen event <=>
   set demands SUBSET set fs)
Proof
  strip_tac >> simp[GSYM rpo_adequate,rpo_at_def] >> rw[] >>
  gvs[NULL_EQ,FILTER_EQ_NIL,EVERY_MEM,SUBSET_DEF] >> metis_tac[]
QED

(* The consumed natural needs no premise. Its continuation independently
   requires a known ground member even before taking another input. *)
Theorem rpr_prefix_alone_insufficient:
  let A = RGround (RLit 9) (RLit 77);
      p = RPRead RNat (RPReturn A (RKnown 9 77 501))
  in rp_walk (p,[]) [7] = SOME ((RPReturn A (RKnown 9 77 501),[7]),[]) /\
     rp_inspect [] [] p [7] [] = RPGap [(9,77,501)] /\
     rp_inspect [] [] p [7] [(9,77,501)] = RPYield A 501
Proof EVAL_TAC
QED
