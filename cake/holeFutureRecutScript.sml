Theory holeFutureRecut
Ancestors holeFuturePair holeFutureCertificate holeFutureWords holeFutureWire
  holeDonation replyProtocolWords replyProtocolObservation list pair option pred_set

Datatype:
  hfr_result = HFRRejected | HFRJoined | HFRProof (num list)
End

(* The obsolete claimed donation/screens never function as premises. The
   two words determine the experiment; the new cut determines the answer. *)
Definition hfr_wordpair_def:
  hfr_wordpair words = case rp_read_rows 5 words of SOME ([u;v;g;s;t],[]) => SOME (u,v) | _ => NONE
End

Theorem hfr_wordpair_negative[simp]:
  hfr_wordpair (hfw_negative u v g s t) = SOME (u,v)
Proof
  simp[hfr_wordpair_def,hfw_negative_def] >>
  mp_tac (Q.SPECL [`[u;v;hfw_facts g;hfw_screen s;hfw_screen t]`,`[]`] rp_read_rows_write) >>
  simp[]
QED

Definition hfr_make_def:
  hfr_make n G vs p slots base u v =
    if LENGTH u <> n \/ LENGTH v <> n \/ ~hfc_enter n G vs p slots base then HFRRejected else
    case hfp_pair base (hfc_view G vs p slots u) (hfc_view G vs p slots v) of
      NONE => HFRJoined | SOME(g,x,y) => HFRProof (hfw_negative u v g x y)
End

Definition hfr_check_def:
  hfr_check n G vs p slots base proof = case hfr_wordpair proof of NONE => HFRRejected
    | SOME(u,v) => hfr_make n G vs p slots base u v
End

Theorem hfr_reissue_exact:
  hfr_make n G vs p slots base u v = HFRProof proof <=>
    hfc_enter n G vs p slots base /\ ?g x y. hfc_split n G vs p slots base u v g x y /\
                                    proof = hfw_negative u v g x y
Proof simp[hfr_make_def,AllCaseEqs(),hfp_source_pair] >> metis_tac[]
QED

Theorem hfr_coalescence:
  hfr_make n G vs p slots base u v = HFRJoined <=>
    hfc_enter n G vs p slots base /\ LENGTH u=n /\ LENGTH v=n /\
    !gift. hfc_screen G vs p slots u (gift ++ base) = hfc_screen G vs p slots v (gift ++ base)
Proof simp[hfr_make_def,AllCaseEqs(),hfp_pair_complete,hfc_actual_screen] >> metis_tac[]
QED

Theorem hfr_eligible:
  hfr_make n G vs p slots base u v <> HFRRejected <=>
  hfc_enter n G vs p slots base /\ LENGTH u=n /\ LENGTH v=n
Proof simp[hfr_make_def,AllCaseEqs()] >> rw[] >> BasicProvers.every_case_tac >> simp[] >> metis_tac[]
QED

Theorem hfr_make_gate:
  hfr_make n G vs p slots base u v = HFRProof next ==>
  hfw_wire (hfw_packet base (hfw_archive 0 n G vs p slots next)) = [1] /\
  hfr_wordpair next = SOME (u,v)
Proof simp[hfr_reissue_exact,hfw_negative_packet] >> metis_tac[hfr_wordpair_negative]
QED

Theorem hfr_move_twice:
  hfr_check n G vs p slots mid original = HFRProof at_mid ==>
  hfr_check n G vs p slots final at_mid = hfr_check n G vs p slots final original
Proof
  simp[hfr_check_def,AllCaseEqs()] >> strip_tac >> gvs[] >>
  imp_res_tac hfr_make_gate >> gvs[]
QED

Theorem hfr_experiment_exists:
  hfc_enter n G vs p slots base /\ LENGTH u=n /\ LENGTH v=n ==>
  ((?q. hfr_make n G vs p slots base u v = HFRProof q) <=>
    ?gift. hfc_screen G vs p slots u (gift ++ base) <> hfc_screen G vs p slots v (gift ++ base))
Proof
  strip_tac >>
  `hfr_make n G vs p slots base u v <> HFRRejected` by metis_tac[hfr_eligible] >>
  Cases_on `hfr_make n G vs p slots base u v` >> gvs[] >> metis_tac[hfr_coalescence,DB.fetch "holeFutureRecut" "hfr_result_distinct"]
QED

(* A recipient may strictly shrink its table, switch to another basis, or
   pay additional debts. An accepted prior certificate provides a pair of
   the correct arity, even if its observations have since coalesced. *)
Theorem hfr_accepted_replacement:
  hfw_wire (hfw_packet before (hfw_archive 0 n G vs p slots original)) = [1] ==>
  ?u v. hfr_wordpair original = SOME (u,v) /\ LENGTH u=n /\ LENGTH v=n /\
    !base. hfc_enter n G vs p slots base ==>
      ((hfr_check n G vs p slots base original = HFRJoined) <=>
         !gift. hfc_screen G vs p slots u (gift ++ base) = hfc_screen G vs p slots v (gift ++ base)) /\
      (!q. hfr_check n G vs p slots base original = HFRProof q ==>
           hfw_wire (hfw_packet base (hfw_archive 0 n G vs p slots q)) = [1] /\
           hfr_wordpair q = SOME (u,v)) /\
      ((?q. hfr_check n G vs p slots base original = HFRProof q) <=>
         ?gift. hfc_screen G vs p slots u (gift ++ base) <> hfc_screen G vs p slots v (gift ++ base))
Proof
  disch_then (strip_assume_tac o REWRITE_RULE [hfw_negative_packet]) >>
  gvs[hfp_source_pair,hfr_check_def] >> rpt strip_tac >>
  metis_tac[hfr_coalescence,hfr_experiment_exists,hfr_make_gate]
QED
