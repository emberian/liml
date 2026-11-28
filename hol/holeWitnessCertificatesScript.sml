Theory holeWitnessCertificates
Ancestors holeProtocol replyProtocolObservation replyProtocol requestTransport
          residentCalculus list

(* These certificates quantify over arbitrary naturals. The first field
   selects a root and the second becomes its query. This is a read of
   a proof-bearing field; the displayed demand retains both coordinates. *)
Definition hw_screen_def:
  hw_screen ws =
    rpo_at [] (hp_pack (hp_run (rq_env ws) (hp_compile [] []
      (RPRead RNat (RPRead RNat (RPRead (RGround (RVar 1) (RVar 0))
        (RPReturn RNat (RLit 7)))))
      [RVar 0; RVar 1; RLit 11])))
End

(* Two completion slots carry correlated values for root and query. *)
Definition hw_tied_def:
  hw_tied (ws:num list) <=>
    HD ws >= 4096 /\ EL 1 ws = 3 * HD ws + 2
End

val _ = case holeWitnessLib.CLASSIFY (2,
  ``λw:num list. hw_tied w /\ EL 1 w < HD w``, ``hw_screen``) of
    holeWitnessLib.Empty proof => ignore (save_thm ("hw_empty",proof))
  | _ => raise Fail "expected an inconsistent partial request";

val _ = case holeWitnessLib.CLASSIFY (2,``hw_tied``,
  ``λw. case hw_screen w of RPONeeds [(r,k,p)] => k - 3*r | _ => 0``) of
    holeWitnessLib.Forced {proof,...} => ignore (save_thm ("hw_forced",proof))
  | _ => raise Fail "expected the same projected query offset";

val _ = case holeWitnessLib.CLASSIFY (2,``hw_tied``,``hw_screen``) of
    holeWitnessLib.Split {proof,...} => ignore (save_thm ("hw_split",proof))
  | _ => raise Fail "expected distinguishable addressed requests";
