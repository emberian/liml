Theory framedAdaptiveCuts
Ancestors framedAdaptive replyAdaptiveCuts replyAdaptive fieldRegraftFusion
          fieldRegraftService fieldRegraftFlight replyProtocolObservation holeDonation list pred_set

(* A clock receipt is public in the raw packet. The observer here reads
   typed questions, values and debts relative to each flight's receipt.
   It may choose its next move using the entire observed exchange. *)
Theorem fac_two_custodians:
  frg_flight f a = SOME (G,env,anch1,r,need) /\ set need SUBSET set fs /\
  frg_flight h b = SOME (H,ws,other,s,more) /\ set more SUBSET set gs ==>
  (rac_same (ffa_wire_view r a xs p f) ([],fs)
            (ffa_wire_view s b ys q h) ([],gs) <=>
   rac_same (rpa_pin G env p xs) ([],fs) (rpa_pin H ws q ys) ([],gs))
Proof
  strip_tac >> rewrite_tac[rac_adaptive_exact] >> metis_tac[ffa_wire_strategies]
QED

(* An open resident regraft supplies both funded legs and the mapped prefix.
   Two distinct current cuts can fund the same displayed field and still
   disagree on which value may legally be supplied to it. *)
Theorem fac_regraft_observation:
  frg_serve fs gs transport a xs p f b q h = frg_success ys (8::payload) ==>
  ?G env H ws anch r s need more.
    frf_funded fs f a p xs G env anch r need /\
    frf_funded gs h b q ys H ws anch s more /\
    (rac_same (ffa_wire_view r a xs p f) ([],fs)
              (ffa_wire_view s b ys q h) ([],gs) <=>
      hd_residue fs (rpo_describe G env p xs) =
      hd_residue gs (rpo_describe H ws q ys) /\
      !gift addr x. rpa_pin G env p xs ([],gift ++ fs) = RPOOpen (RPOField addr) ==>
        (rpa_admits (gift ++ fs) addr x <=> rpa_admits (gift ++ gs) addr x) /\
        (rpa_admits (gift ++ fs) addr x ==>
          rac_same (rpa_pin G env p xs) ([x],gift ++ fs) (rpa_pin H ws q ys) ([x],gift ++ gs)))
Proof
  strip_tac >> drule frf_open_handoff >> strip_tac >>
  qexistsl_tac [`G`,`av`,`H`,`bv`,`anch`,`ra`,`rb`,`an`,`bn`] >> simp[] >>
  `rac_same (ffa_wire_view ra a xs p f) ([],fs) (ffa_wire_view rb b ys q h) ([],gs) <=>
   rac_same (rpa_pin G av p xs) ([],fs) (rpa_pin H bv q ys) ([],gs)` by
    (irule fac_two_custodians >> fs[frf_funded_def] >> simp[] >> metis_tac[]) >>
  simp[] >> MATCH_ACCEPT_TAC
    (SIMP_RULE (srw_ss()) [LET_THM] (Q.INST [`xs` |-> `[]`,`ys` |-> `[]`] rac_pinned_bisimulation))
QED
