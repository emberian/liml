Theory replyProtocolDecision
Ancestors replyProtocolDepth replyProtocolObservation replyProtocolCut replyProtocol
          residentCalculus requestTransport list

Definition rpd_same_def:
  rpd_same G vs p H ws q <=>
    !xs fs. rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs) =
            rpo_screen (REVERSE xs ++ ws) (rp_inspect H ws q xs fs)
End

Theorem rpd_symbolic:
  rpd_same G vs p H ws q <=>
  rpd_all (MAX (rpd_depth p) (rpd_depth q))
    (λxs. rpo_describe G vs p xs = rpo_describe H ws q xs) []
Proof rewrite_tac[rpd_same_def,rpd_reduce_comparison]
QED

(* A concrete discriminator eliminates every universal claim about this pair
   of edited schemas. Both authority tables used by the observer are finite. *)
Theorem rpd_distinguish:
  ~rpd_same G vs p H ws q <=>
  ?xs. LENGTH xs <= MAX (rpd_depth p) (rpd_depth q) /\
    let a = rpo_describe G vs p xs ; b = rpo_describe H ws q xs ;
        full = rpo_needs a ++ rpo_needs b in
      rpo_at [] a <> rpo_at [] b \/ rpo_at full a <> rpo_at full b
Proof
  simp[rpd_symbolic,rpd_all_exact,LET_THM] >>
  metis_tac[rpo_two_cuts]
QED

Definition rpd_bad_def:
  rpd_bad G vs p H ws q xs <=>
    rpo_describe G vs p xs <> rpo_describe H ws q xs
End

Definition rpd_covered_def:
  rpd_covered (bad : num list -> bool) n <=>
    !xs. LENGTH xs <= n ==> ~bad xs
End

Theorem rpd_certificate:
  rpd_same G vs p H ws q <=>
  rpd_covered (rpd_bad G vs p H ws q) (MAX (rpd_depth p) (rpd_depth q))
Proof simp[rpd_symbolic,rpd_all_exact,rpd_covered_def,rpd_bad_def]
QED

Theorem rpd_cover_zero:
  (!xs. LENGTH xs = 0 ==> ~bad xs) ==> rpd_covered bad 0
Proof simp[rpd_covered_def]
QED

Theorem rpd_cover_step:
  !n. rpd_covered bad n /\ (!xs. LENGTH xs = SUC n ==> ~bad xs) ==>
      rpd_covered bad (SUC n)
Proof
  rw[rpd_covered_def] >>
  Cases_on `LENGTH xs = SUC n` >> gvs[] >>
  first_x_assum irule >> decide_tac
QED

Definition rpd_observe_def:
  rpd_observe G vs p xs fs =
    rpo_screen (REVERSE xs ++ vs) (rp_inspect G vs p xs fs)
End

Theorem rpd_observed_difference:
  rpd_observe G vs p xs fs <> rpd_observe H ws q xs fs ==>
  ~rpd_same G vs p H ws q
Proof simp[rpd_observe_def,rpd_same_def] >> metis_tac[]
QED

Definition rpd_before_def:
  rpd_before G vs p H ws q n <=>
    !xs fs. LENGTH xs < n ==>
      rpd_observe G vs p xs fs = rpd_observe H ws q xs fs
End

Theorem rpd_before_zero:
  rpd_before G vs p H ws q 0
Proof simp[rpd_before_def]
QED

Theorem rpd_before_suc:
  !n. rpd_covered (rpd_bad G vs p H ws q) n ==>
      rpd_before G vs p H ws q (SUC n)
Proof
  simp[rpd_before_def,rpd_observe_def,rpd_covered_def,rpd_bad_def,
       GSYM rpo_adequate,arithmeticTheory.LESS_EQ] >> metis_tac[]
QED
