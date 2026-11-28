Theory requestKeyNormal
Ancestors
  requestTransport residentSubstitutionEquality residentConversion
  residentConvertedTyping residentCalculus arithmetic list

(* Fixed-context coordinates for an open natural index. After the intercept, the
   list stores basis values from index n-1 down to 0. Subtracting the intercept
   from a basis value gives that variable's coefficient.
   A large coefficient takes one natural, even for a chain of doubling lets. *)
Definition rq_key_coords_def:
  rq_key_coords 0 t = [] /\
  rq_key_coords (SUC n) t = rc_eval (cv_basis n) t :: rq_key_coords n t
End

Definition rq_key_nf_def:
  rq_key_nf n t = (rc_eval cv_zero t,rq_key_coords n t)
End

Theorem rq_coords_length:
  !n t. LENGTH (rq_key_coords n t) = n
Proof
  Induct >> simp[rq_key_coords_def]
QED

Theorem rq_coords_exact:
  !n t u. (rq_key_coords n t = rq_key_coords n u) <=>
    !i. i < n ==> rc_eval (cv_basis i) t = rc_eval (cv_basis i) u
Proof
  Induct >> simp[rq_key_coords_def,DECIDE ``!i n. i < SUC n <=> i = n \/ i < n``,
    DISJ_IMP_THM,FORALL_AND_THM]
QED

Theorem rq_outer_basis[local]:
  cv_synth J G t A /\ LENGTH G <= i ==>
  rc_eval (cv_basis i) t = rc_eval cv_zero t
Proof
  strip_tac >> irule cv_synth_reads_context >> qexistsl_tac [`A`,`G`,`J`] >>
  simp[cv_env_agree_def,cv_basis_def,cv_zero_def] >> decide_tac
QED

Theorem rq_key_nf_complete:
  cv_synth J G l RNat /\ cv_synth J G r RNat ==>
  (rq_key_nf (LENGTH G) l = rq_key_nf (LENGTH G) r <=> cv_index_equal l r)
Proof
  strip_tac >> simp[rq_key_nf_def,rq_coords_exact] >> eq_tac
  >- (strip_tac >> simp[cv_index_equal_def,EVERY_MEM] >> rpt strip_tac >>
      Cases_on `i < LENGTH G` >> fs[] >> metis_tac[rq_outer_basis,NOT_LESS]) >>
  simp[cv_index_equal_exact]
QED

Theorem rq_formed_nf_complete:
  cv_decide fs (MAP (K RNat) vals) l RNat /\
  cv_decide fs (MAP (K RNat) vals) r RNat ==>
  (rq_key_nf (LENGTH vals) l = rq_key_nf (LENGTH vals) r <=> cv_index_equal l r)
Proof
  simp[cv_decide_exact,cv_accept_def] >> strip_tac >>
  metis_tac[rq_key_nf_complete,LENGTH_MAP]
QED

(* This is the defining equation supplied to the certifying translator. *)
Theorem rq_run_normal_eq:
  rq_run fs vals start prefix suffix lhs rhs warrant reply body B =
    let G = MAP (K RNat) vals ;
        old = rq_port start prefix ;
        dest = rq_port start (prefix ++ suffix) ;
        key = rc_eval (rq_env vals) rhs ;
        clock = rq_clock_code (prefix ++ suffix) ;
        e = rq_env (reply::warrant::clock::dest::vals)
    in
      if cv_decide fs G lhs RNat /\ cv_decide fs G rhs RNat /\
         rq_key_nf (LENGTH vals) lhs = rq_key_nf (LENGTH vals) rhs /\
         rq_supported fs old key warrant reply /\ rq_supported fs dest key warrant reply /\
         cv_decide fs (rq_context rhs vals) body B
      then [1;key;dest;clock;rc_eval e body] else [0]
Proof
  Cases_on `cv_decide fs (MAP (K RNat) vals) lhs RNat` >>
  Cases_on `cv_decide fs (MAP (K RNat) vals) rhs RNat` >>
  simp[rq_run_def,LET_THM] >> metis_tac[rq_formed_nf_complete]
QED
